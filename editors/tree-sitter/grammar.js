// Generated from spec/grammar_spec.rama — do not hand-edit.
// Regenerate via: rama tools/syntax_gen.rama

module.exports = grammar({
  name: 'rama',

  extras: $ => [
    /\s+/,
    $.doc_comment,
    $.line_comment,
    $.block_comment,
  ],

  word: $ => $.identifier,

  rules: {
    source_file: $ => seq(
      optional($.shebang),
      repeat($._node),
    ),

    shebang: $ => /#![^\n]*/,

    doc_comment: $ => token(prec(2, seq(choice('///', '//!'), /[^\n]*/))),
    line_comment: $ => token(prec(1, seq('//', /[^\n]*/))),
    block_comment: $ => token(seq('/*', /[^*]*\*+([^/*][^*]*\*+)*/, '/')),

    _node: $ => choice(
      $.fn_item,
      $.struct_item,
      $.enum_item,
      $.inductive_item,
      $.proof_item,
      $.proto_item,
      $.attribute,
      $.primitive,
      $.impl_item,
      $.use_item,
      $.dsl_block,
      $.call_expression,
      $.block,
      $.parenthesized,
      $.bracketed,
      $.raw_multiline_string,
      $.f_multiline_string,
      $.multiline_string,
      $.raw_string,
      $.f_string,
      $.string,
      $.char_literal,
      $.number,
      $.boolean,
      $.keyword_decl,
      $.keyword_control,
      $.keyword_memory,
      $.keyword_proof,
      $.keyword_logic,
      $.primitive_type,
      $.type_identifier,
      $.identifier,
      $.operator,
      $.quote_prefix,
      '.', ',', ':', ';', '?', '#',
    ),

    fn_item: $ => prec(3, seq('fn', field('name', choice($.identifier, $.type_identifier)))),
    struct_item: $ => prec(3, seq('struct', field('name', choice($.identifier, $.type_identifier)))),
    enum_item: $ => prec(3, seq('enum', field('name', choice($.identifier, $.type_identifier)))),
    inductive_item: $ => prec(3, seq('inductive', field('name', choice($.identifier, $.type_identifier)))),
    proof_item: $ => prec(3, seq('proof', field('name', choice($.identifier, $.type_identifier)))),
    proto_item: $ => prec(3, seq('proto', field('name', choice($.identifier, $.type_identifier)))),
    impl_item: $ => prec(3, seq('impl', optional($._prefix), field('proto', choice($.identifier, $.type_identifier)), 'for', optional($._prefix), field('type', choice($.identifier, $.type_identifier)))),
    attribute: $ => /@[a-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)?/,
    primitive: $ => /#[a-z_][A-Za-z0-9_]*/,
    _prefix: $ => seq($.identifier, '.'),
    use_item: $ => prec.right(3, seq('use', $.module_path, optional(seq('as', field('prefix', $.identifier))))),
    module_path: $ => /[A-Za-z0-9_.@\/-]+/,

    dsl_block: $ => prec(4, seq(field('name', $.identifier), '!', optional(field('args', $.dsl_paren)), field('body', $.dsl_body))),
    dsl_body: $ => seq('{', repeat($._dsl_atom), '}'),
    dsl_paren: $ => seq('(', repeat($._dsl_atom), ')'),
    dsl_bracket: $ => seq('[', repeat($._dsl_atom), ']'),
    dsl_call: $ => prec(2, seq(field('function', $.identifier), $.dsl_paren)),
    dsl_hex_color: $ => token(prec(5, /#[0-9a-fA-F]{3,8}/)),
    dsl_single_string: $ => token(prec(3, /'[^'\n]*'/)),
    dsl_keyword: $ => choice(
      'SELECT', 'FROM', 'WHERE', 'CREATE', 'TABLE', 'INSERT', 'INTO', 'VALUES',
      'UPDATE', 'SET', 'DELETE', 'ORDER', 'BY', 'GROUP', 'JOIN', 'ON', 'AS', 'AND', 'OR', 'NOT',
      'theorem', 'given', 'by', 'rec', 'fun', 'with', 'then', 'def', 'defn', 'cond', 'recur',
    ),
    _dsl_atom: $ => choice(
      $.dsl_body,
      $.dsl_paren,
      $.dsl_bracket,
      $.dsl_call,
      $.dsl_hex_color,
      $.string,
      $.dsl_single_string,
      $.number,
      $.boolean,
      $.keyword_control,
      $.keyword_decl,
      $.keyword_proof,
      $.dsl_keyword,
      $.type_identifier,
      $.identifier,
      $.operator,
      /[^{}()\[\]"'A-Za-z0-9_#\/\s]+/,
      '#',
      "'",
    ),

    call_expression: $ => prec(2, seq(field('function', $.identifier), $.parenthesized)),

    block: $ => seq('{', repeat($._node), '}'),
    parenthesized: $ => seq('(', repeat($._node), ')'),
    bracketed: $ => seq('[', repeat($._node), ']'),

    raw_multiline_string: $ => token(prec(5, choice(
      seq('r"""', repeat(choice(/[^"]+/, /"[^"]/, /""[^"]/)), '"""'),
      seq('r#"""', repeat(choice(/[^"]+/, /"[^"]/, /""[^"]/, /"""[^#]/)), '"""#'),
    ))),

    f_multiline_string: $ => token(prec(5, seq(
      'f"""',
      repeat(choice(/[^"\\]+/, /\\./, /"[^"]/, /""[^"]/)),
      '"""',
    ))),

    multiline_string: $ => token(prec(4, seq(
      '"""',
      repeat(choice(/[^"\\]+/, /\\./, /"[^"]/, /""[^"]/)),
      '"""',
    ))),

    raw_string: $ => token(prec(4, choice(
      seq('r"', /[^"]*/, '"'),
      /r#"([^"]|"+[^"#])*"+#/,
      /r##"([^"]|"+((#)"+)*(#)?[^"#])*"+((#)"+)*##/,
      /r###"([^"]|"+((#|##)"+)*(#|##)?[^"#])*"+((#|##)"+)*###/,
      /r####"([^"]|"+((#|##|###)"+)*(#|##|###)?[^"#])*"+((#|##|###)"+)*####/,
    ))),

    f_string: $ => token(prec(4, seq(
      'f"',
      repeat(choice(/[^"\\{]/, /\\./, '{{', /\{([^"{}\\\n]|"([^"\\\n]|\\.)*")*\}/, '{')),
      '"',
    ))),
    string: $ => token(prec(3, seq('"', repeat(choice(/[^"\\]+/, /\\./)), '"'))),
    char_literal: $ => token(prec(3, seq("'", choice(/[^'\\\n]/, /\\./), "'"))),
    quote_prefix: $ => "'",

    number: $ => token(choice(
      /0[xX][0-9a-fA-F_]+/,
      /[0-9][0-9_]*(\.[0-9_]+)?/,
    )),

    boolean: $ => choice('true', 'false'),

    keyword_decl: $ => choice('axiom', 'as', 'pub', 'mod', 'comptime', 'total', 'checkfree', 'ghost'),
    keyword_control: $ => choice('let', 'if', 'else', 'match', 'while', 'for', 'in', 'loop', 'return', 'break', 'continue', 'is_a', 'is_not_a'),
    keyword_memory: $ => choice('mut', 'own', 'move', 'region', 'provide', 'needs', 'requires', 'ensures'),
    keyword_proof: $ => choice('refl', 'omega', 'ring', 'decide', 'rw', 'rw_rev', 'trans', 'cong', 'sym', 'absurd', 'sorry', 'Eq', 'And', 'Or', 'Not', 'False'),
    keyword_logic: $ => choice('fact', 'rule', 'query'),
    primitive_type: $ => choice('i64', 'i32', 'u64', 'u32', 'u8', 'f64', 'f32', 'bool', 'str', 'ptr', 'void', 'Code'),
    operator: $ => choice('|>', '->', '=>', ':-', '..', '<=', '>=', '==', '!=', '&&', '||', '<<', '>>', '+=', '-=', '+', '-', '*', '/', '%', '<', '>', '=', '!', '&', '|', '^', '~', '@'),

    type_identifier: $ => /[A-Z][A-Za-z0-9_]*/,
    identifier: $ => /[a-z_][A-Za-z0-9_]*/,
  },
});
