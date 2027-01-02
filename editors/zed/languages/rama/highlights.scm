
;;; Generated from spec/grammar_spec.rama — do not hand-edit.

;;; Comments
(doc_comment) @comment.doc
(line_comment) @comment
(block_comment) @comment
(shebang) @comment

;;; Strings and characters
(string) @string
(multiline_string) @string
(f_string) @string.special
(f_multiline_string) @string.special
(raw_string) @string
(raw_multiline_string) @string
(char_literal) @string

;;; Literals
(number) @number
(boolean) @boolean

;;; Declarations and definitions
(fn_item name: (_) @function)
(proof_item name: (_) @function.special)
(struct_item name: (_) @type)
(enum_item name: (_) @type)
(inductive_item name: (_) @type)
(proto_item name: (_) @type)
(impl_item proto: (_) @type type: (_) @type)
(use_item (module_path) @string.special)

;;; Annotations and raw primitives
(attribute) @attribute
(primitive) @function.builtin

;;; Calls and internal DSL macros
(call_expression function: (_) @function)
(dsl_call function: (_) @function)
(dsl_hex_color) @constant
(dsl_single_string) @string
(dsl_keyword) @keyword
(dsl_block name: (_) @function.macro)
(dsl_block "!" @punctuation.special)

;;; Keywords — declarations
[
  "fn"
  "struct"
  "enum"
  "inductive"
  "proof"
  "axiom"
  "proto"
  "impl"
  "use"
  "as"
  "pub"
  "mod"
  "comptime"
  "total"
  "checkfree"
  "ghost"
] @keyword

;;; Keywords — control flow
[
  "let"
  "if"
  "else"
  "match"
  "while"
  "for"
  "in"
  "loop"
  "return"
  "break"
  "continue"
  "is_a"
  "is_not_a"
] @keyword

;;; Keywords — memory, capabilities, and contracts
[
  "mut"
  "own"
  "move"
  "region"
  "provide"
  "needs"
  "requires"
  "ensures"
] @keyword

;;; Keywords — proofs and tactics
[
  "refl"
  "omega"
  "ring"
  "decide"
  "rw"
  "rw_rev"
  "trans"
  "cong"
  "sym"
  "absurd"
  "sorry"
  "Eq"
  "And"
  "Or"
  "Not"
  "False"
] @keyword

;;; Keywords — declarative Datalog
[
  "fact"
  "rule"
  "query"
] @keyword

;;; Primitive and user types
[
  "i64"
  "i32"
  "u64"
  "u32"
  "u8"
  "f64"
  "f32"
  "bool"
  "str"
  "ptr"
  "void"
  "Code"
] @type.builtin
(type_identifier) @type

;;; Operators and punctuation
(operator) @operator
(quote_prefix) @operator
["(" ")" "[" "]" "{" "}"] @punctuation.bracket
["." "," ":" ";" "?"] @punctuation.delimiter
