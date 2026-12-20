//! Shared request boundary for CLI, replay and Python. No process-global study.
use crate::{Report, Request};
use serde::{Deserialize, Serialize};
use thiserror::Error;

pub const MAX_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Error)]
pub enum RecordError {
    #[error("request exceeds 16 MiB")]
    TooLarge,
    #[error(transparent)]
    Json(#[from] serde_json::Error),
    #[error(transparent)]
    Analysis(#[from] crate::Error),
    #[error("saved answer differs from recomputation on its recorded request")]
    Changed,
}

#[derive(Serialize)]
pub struct Record {
    pub request: Request,
    pub report: Report,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Saved {
    request: Request,
    report: serde_json::Value,
}

/// serde_json::Value normally keeps the last occurrence. Check the original
/// token stream before converting any part of the record to a map. Compare
/// decoded keys so an escaped spelling cannot hide a duplicate member.
struct Unique;

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        d.deserialize_any(Unique)
    }
}

impl<'de> serde::de::Visitor<'de> for Unique {
    type Value = Self;

    fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("a JSON value with unique object keys")
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self, A::Error> {
        let mut keys = std::collections::BTreeSet::new();
        while let Some(key) = map.next_key::<String>()? {
            if !keys.insert(key) {
                return Err(serde::de::Error::custom("duplicate JSON object key"));
            }
            map.next_value::<Self>()?;
        }
        Ok(self)
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self, A::Error> {
        while seq.next_element::<Self>()?.is_some() {}
        Ok(self)
    }

    fn visit_unit<E>(self) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_bool<E>(self, _: bool) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_i64<E>(self, _: i64) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_u64<E>(self, _: u64) -> Result<Self, E> {
        Ok(self)
    }
    fn visit_str<E>(self, _: &str) -> Result<Self, E> {
        Ok(self)
    }
}

impl Record {
    /// Keep the exact request text for independent verification, including
    /// key order, omitted defaults and decimal spellings. Only validated JSON
    /// can reach the splice. No output escapes if serialization fails.
    pub fn retaining_input(input: &[u8]) -> Result<Vec<u8>, RecordError> {
        let record = Self::run(input)?;
        let mut bytes = Vec::with_capacity(input.len() + 32);
        bytes.extend_from_slice(br#"{"request":"#);
        bytes.extend_from_slice(input);
        bytes.extend_from_slice(br#","report":"#);
        serde_json::to_writer(&mut bytes, &record.report)?;
        bytes.push(b'}');
        Ok(bytes)
    }

    pub fn run(input: &[u8]) -> Result<Self, RecordError> {
        if input.len() > MAX_BYTES {
            return Err(RecordError::TooLarge);
        }
        serde_json::from_slice::<Unique>(input)?;
        let request: Request = serde_json::from_slice(input)?;
        let report = request.run()?;
        Ok(Self { request, report })
    }
    /// Recompute against the included evidence. This does not authenticate its origin.
    pub fn replay(input: &[u8]) -> Result<Self, RecordError> {
        serde_json::from_slice::<Unique>(input)?;
        let saved: Saved = serde_json::from_slice(input)?;
        let report = saved.request.run()?;
        if serde_json::to_value(&report)? != saved.report {
            return Err(RecordError::Changed);
        }
        Ok(Self {
            request: saved.request,
            report,
        })
    }
}
