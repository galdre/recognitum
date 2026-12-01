# Editor support: linting and indentation

The library ships a clj-kondo configuration, which clj-kondo and clojure-lsp use to read the
defining macros, and the macros carry indentation metadata. Neither changes what the macros
accept: the macros themselves are the authority on a definition, and they refuse a wrong one
when its namespace loads.

## Importing the lint configuration

The configuration is on the classpath, under `clj-kondo.exports/recognitum/recognitum`. To copy
it into a project, make the project's `.clj-kondo` directory and run:

```text
clj-kondo --lint "$(clojure -Spath)" --copy-configs --skip-lint
```

clj-kondo 2026.10.20 reads the copied configuration as it stands: the project's
`.clj-kondo/config.edn` needs no entry for it.

## What the lint reports

The configuration teaches clj-kondo and clojure-lsp the definition forms. It lints method
bodies as clj-kondo lints the method bodies of a `defrecord`. Its own findings carry linter
names that begin with `:recognitum/`.

It reports most of the mistakes that the macros refuse:

- a misspelled wait, concern, input or field;
- a read (`rec/fetch`, `rec/fetch-each`) outside a check body, or inside a function that the
  body builds;
- one of the names that the library reserves for its own reads, such as `&field` and `&fetch`,
  written in a check body;
- a `rec/defcopy` map that does not name every check of the bundle;
- a bundle bound twice in one type;
- waits that form a cycle;
- a checks section after a protocol.

It always reports these three:

- a check's `:concerns`, `:override` or a concern's id as a key written on both a clause and its
  name (`:recognitum/written-twice`), or on a clause's waits, on `rec/checks`, on a bundle
  binding's head or on an input clause, where the macros refuse them
  (`:recognitum/misplaced-flag`); a concern written on each of a clause and its name
  (`:recognitum/written-twice`); and a map as the value of `:concerns`
  (`:recognitum/concerns-form`). A concern's id as a key counts where the concern is one the
  lint knows;
- a concern and a field or a check of a type of one name, in one file
  (`:recognitum/name-clash`);
- `::name` where the `ns` form refers `name` from another namespace
  (`:recognitum/undeclared-concern`).

It warns, and does not report an error, of a key on a clause or its name that is a qualified
keyword of a namespace that defines concerns, where the key names none of them, as a misspelled
`^::organc` does: the macros accept the key and give the check no concern. The lint knows the
concerns of the file it lints and those of other namespaces in clj-kondo's cache. A project that
writes keys of its own there turns the warning off, and keeps every other finding, with:

```text
{:linters {:recognitum/unknown-concern-key {:level :off}}}
```

## What the lint does not report

- **It reports no error in a definition that the macros accept.** It warns of two forms that
  the macros accept: the key above that names no concern, and `rec/extant?` or
  `rec/when-extant` of a required field (`:recognitum/extant-on-required`), for which the
  macros print a warning too.
- **It may miss a mistake that the macros refuse.** A definition that lints clean can still be
  refused when its namespace loads.
- **Cycles through check bodies.** The lint reports the cycles of the waits that the forms
  list, and of the fields that bindings name in `:when-extant`. It does not read check bodies,
  so only the macros report a cycle through a field that a body reads.
- **Cycles through another namespace.** The lint sees one form at a time, so only the macros
  report a cycle through the waits of a bundle that another namespace defines.

## Docstrings of copied checks

Under clj-kondo's `:missing-docstring` linter, a check that `rec/defcopy` copied from a
documented check is not reported, once clj-kondo has analyzed the namespace that defines the
bundle. Until then, as on a fresh cache, every copied check is reported. Where the bundle is
defined in another file, an editor may show the copy without its docstring. At run time,
`(doc ...)` shows the docstring.

## Indentation

The macros carry `:style/indent` metadata, which CIDER and clojure-lsp read. `clojure-lsp format`
reads it when it is run with `--analysis '{:type :project-and-shallow-analysis}'`.

- `rec/defproven` and `rec/defproven-in` indent as `defrecord` does.
- `rec/defchecks`, `rec/defcopy` and `rec/defcontext` indent as `defn` does.
- `rec/defconcern` and `rec/when-extant` indent as `when` does.

cljfmt, up to 0.16.6 at least, misindents a clause whose metadata is written before it, the
form the library's documents use: it aligns the clause's body under its wait vector. A clause
whose metadata is written on its name is indented as written.

With cljfmt alone, or with Calva's formatter, add the same rules to the project's
`.cljfmt.edn`:

```text
{:extra-indents {recognitum.core/defproven    [[:block 2] [:inner 1]]
                 recognitum.core/defproven-in [[:block 2] [:inner 1]]
                 recognitum.core/defchecks    [[:inner 0] [:inner 1]]
                 recognitum.core/defcopy      [[:inner 0]]
                 recognitum.core/defconcern   [[:block 1]]
                 recognitum.core/defcontext   [[:inner 0]]
                 recognitum.core/when-extant  [[:block 1]]}}
```
