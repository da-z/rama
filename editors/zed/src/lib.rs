use zed_extension_api::{
    self as zed, settings::LspSettings, Command, LanguageServerId, Result, Worktree,
};

struct RamaExtension;

impl zed::Extension for RamaExtension {
    fn new() -> Self {
        Self
    }

    fn language_server_command(
        &mut self,
        language_server_id: &LanguageServerId,
        worktree: &Worktree,
    ) -> Result<Command> {
        let bin = LspSettings::for_worktree(language_server_id.as_ref(), worktree)
            .ok()
            .and_then(|s| s.binary);
        let command = bin
            .as_ref()
            .and_then(|b| b.path.clone())
            .or_else(|| worktree.which("rama"))
            .unwrap_or_else(|| format!("{}/stage1/rama", worktree.root_path()));
        let args = bin
            .as_ref()
            .and_then(|b| b.arguments.clone())
            .unwrap_or_else(|| vec!["lsp".to_string()]);
        let env = bin
            .and_then(|b| b.env)
            .map(|m| m.into_iter().collect())
            .unwrap_or_default();
        Ok(Command { command, args, env })
    }
}

zed::register_extension!(RamaExtension);
