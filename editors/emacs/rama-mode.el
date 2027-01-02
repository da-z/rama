;;; rama-mode.el --- Major mode for Rama (generated from spec/grammar_spec.rama) -*- lexical-binding: t; -*-

(defconst rama-keywords '("fn" "struct" "enum" "inductive" "proof" "axiom" "proto" "impl" "use" "as" "pub" "mod" "comptime" "total" "checkfree" "ghost" "let" "if" "else" "match" "while" "for" "in" "loop" "return" "break" "continue" "is_a" "is_not_a" "mut" "own" "move" "region" "provide" "needs" "requires" "ensures" "refl" "omega" "ring" "decide" "rw" "rw_rev" "trans" "cong" "sym" "absurd" "sorry" "Eq" "And" "Or" "Not" "False" "fact" "rule" "query"))
(defconst rama-types '("i64" "i32" "u64" "u32" "u8" "f64" "f32" "bool" "str" "ptr" "void" "Code"))

(defvar rama-mode-syntax-table
  (let ((st (make-syntax-table)))
    (modify-syntax-entry ?/ ". 124b" st)
    (modify-syntax-entry ?* ". 23" st)
    (modify-syntax-entry ?\n "> b" st)
    st))

(defvar rama-font-lock-keywords
  `((,(regexp-opt rama-keywords 'words) . font-lock-keyword-face)
    (,(regexp-opt rama-types 'words) . font-lock-type-face)
    ("\\b\\([a-z_][A-Za-z0-9_]*\\)!" 1 font-lock-preprocessor-face)
    ("\\b[A-Z][A-Za-z0-9_]*\\b" . font-lock-type-face)))

;;;###autoload
(define-derived-mode rama-mode prog-mode "Rama"
  "Major mode for editing Rama source files."
  :syntax-table rama-mode-syntax-table
  (setq-local font-lock-defaults '(rama-font-lock-keywords))
  (setq-local comment-start "// ")
  (setq-local tab-width 4))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.rama\\'" . rama-mode))

(with-eval-after-load 'eglot
  (add-to-list 'eglot-server-programs '(rama-mode . ("rama" "lsp"))))

(provide 'rama-mode)
