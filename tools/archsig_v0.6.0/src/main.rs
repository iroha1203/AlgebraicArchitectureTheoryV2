//! `archsig` CLI エントリポイント（統一 `archsig-cli` 実行・終了コード `ExitCode` 配送）。

use std::process::ExitCode;

fn main() -> ExitCode {
    let code = archsig::run_process(std::env::args_os().skip(1), std::env::current_dir());
    ExitCode::from(code)
}

#[cfg(test)]
mod tests {
    use archsig::platform::PlatformError;
    use archsig::{collect_utf8_args, signal_init_failure_envelope};
    use archsig_ir::{ResponseEnvelope, Verdict};
    use std::ffi::OsString;

    type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

    #[test]
    fn signal_init_failure_envelope_has_exit_70_and_wire_contract() {
        let err = PlatformError {
            operation: "signal_init",
            message: "injected failure".to_owned(),
        };
        let env = signal_init_failure_envelope(&err);
        assert_eq!(env.exit_code, 70);
        assert_eq!(env.verdict, Verdict::Error);
        assert!(env.validate(false).is_ok());
    }

    #[test]
    #[cfg(unix)]
    fn non_utf8_arg_produces_usage_exit_64_envelope() {
        use std::os::unix::ffi::OsStringExt;
        let bad = OsString::from_vec(vec![b'a', 0xff, b'b']);
        let err = collect_utf8_args([bad]).err();
        assert!(err.is_some());
        if let Some(env) = err {
            assert_eq!(env.exit_code, 64);
            assert_eq!(env.verdict, Verdict::Usage);
            assert_eq!(env.issues[0].code, "cli.invalid_utf8_arg");
            assert!(env.validate(false).is_ok());
        }
    }

    #[test]
    fn version_runs_through_cli_entrypoint() -> TRes {
        let cwd = std::env::current_dir()?;
        let out = archsig_cli::run_cli(&["version".to_owned()], &cwd);
        assert_eq!(out.exit_code, 0);
        let env = ResponseEnvelope::from_json_bytes(out.stdout.trim().as_bytes())?;
        assert_eq!(env.verdict, Verdict::Established);
        Ok(())
    }
}
