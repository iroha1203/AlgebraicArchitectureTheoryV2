use super::*;
use std::io::{self, Write};

struct ShortWriter {
    bytes: Vec<u8>,
    remaining: Option<usize>,
    interrupted: bool,
}
impl Write for ShortWriter {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.interrupted {
            self.interrupted = false;
            return Err(io::ErrorKind::Interrupted.into());
        }
        if self.remaining == Some(0) {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let count = bytes.len().min(3).min(self.remaining.unwrap_or(usize::MAX));
        self.bytes.extend_from_slice(&bytes[..count]);
        if let Some(left) = &mut self.remaining {
            *left -= count;
        }
        Ok(count)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
#[test]
fn streaming_keeps_canonical_bytes_for_short_writes_and_utf8_escapes() {
    for count in [0, 255, 256, 257] {
        let text = format!(
            "{}{}\"\\終",
            "雪".repeat(count),
            (0u8..32).map(char::from).collect::<String>()
        );
        let value = Json::obj([
            ("é", Json::str(text)),
            (
                "a",
                Json::Arr(vec![
                    Json::Bool(true),
                    Json::Nat(u64::MAX),
                    Json::Obj(JsonObject::new()),
                ]),
            ),
        ]);
        let expected = value.canonical();
        let mut writer = ShortWriter {
            bytes: vec![],
            remaining: None,
            interrupted: true,
        };
        value.write_canonical(&mut writer).unwrap();
        assert_eq!(writer.bytes, expected.as_bytes());
        assert!(expected.contains("\\u000a"));
        assert!(!expected.contains("\\n"));
    }
}
#[test]
fn streaming_errors_preserve_only_the_written_prefix() {
    let value = Json::obj([
        ("é", Json::str("雪\n\"\\終")),
        ("a", Json::Arr(vec![Json::Nat(7)])),
    ]);
    let expected = value.canonical();
    for at in 0..expected.len() {
        let mut writer = ShortWriter {
            bytes: vec![],
            remaining: Some(at),
            interrupted: false,
        };
        let error = value.write_canonical(&mut writer).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
        assert_eq!(writer.bytes, expected.as_bytes()[..at]);
    }
}
#[test]
fn streaming_deep_tree_uses_the_stack_safe_encoder() {
    let mut value = Json::Bool(false);
    for _ in 0..10_000 {
        value = Json::Arr(vec![value]);
    }
    let mut bytes = Vec::new();
    value
        .write_canonical_with_max_depth(&mut bytes, 16_384)
        .unwrap();
    assert_eq!(bytes.len(), 20_005);
    assert_eq!(&bytes[..10_000], vec![b'['; 10_000]);
    assert_eq!(&bytes[10_000..10_005], b"false");
    assert_eq!(&bytes[10_005..], vec![b']'; 10_000]);
}

#[test]
fn default_encoder_accepts_depth_256_and_rejects_depth_257() {
    let mut at_limit = Json::Bool(false);
    for _ in 0..crate::limits::DEFAULT_MAX_JSON_DEPTH {
        at_limit = Json::Arr(vec![at_limit]);
    }
    let mut bytes = Vec::new();
    at_limit.write_canonical(&mut bytes).unwrap();
    assert!(
        at_limit
            .canonical_controlled::<Box<crate::issue::Issue>>(
                &Control::unlimited(),
                Checkpoint::Expression
            )
            .is_ok()
    );

    let over_limit = Json::Arr(vec![at_limit]);
    let err = over_limit.write_canonical(&mut Vec::new()).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("JSON nesting depth exceeds limit"));

    let ctrl_err = over_limit
        .canonical_controlled::<Box<crate::issue::Issue>>(
            &Control::unlimited(),
            Checkpoint::Expression,
        )
        .unwrap_err();
    assert_eq!(ctrl_err.code, crate::issue::Code::Syntax);
    assert!(
        ctrl_err
            .message
            .contains("JSON nesting depth exceeds limit")
    );
}

#[test]
fn streaming_compact_reference_arrays_keep_bytes_short_writes_and_error_prefixes() {
    for indices in [vec![], vec![0], vec![2, 1, 2, usize::MAX]] {
        let plain = Json::obj([
            ("é", Json::str("雪\n\"\\終")),
            (
                "a",
                Json::Arr(
                    indices
                        .iter()
                        .map(|index| Json::obj([("node", Json::str(format!("n{index}")))]))
                        .collect(),
                ),
            ),
        ]);
        let compact = Json::obj([
            ("é", Json::str("雪\n\"\\終")),
            ("a", Json::NodeReferences(indices)),
        ]);
        let expected = plain.canonical();
        assert_eq!(compact.canonical(), expected);
        let mut writer = ShortWriter {
            bytes: vec![],
            remaining: None,
            interrupted: true,
        };
        compact.write_canonical(&mut writer).unwrap();
        assert_eq!(writer.bytes, expected.as_bytes());
        for at in 0..expected.len() {
            let mut writer = ShortWriter {
                bytes: vec![],
                remaining: Some(at),
                interrupted: false,
            };
            let error = compact.write_canonical(&mut writer).unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
            assert_eq!(writer.bytes, expected.as_bytes()[..at]);
        }
    }
}
