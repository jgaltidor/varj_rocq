# Changelog

Notable changes in each [release](https://github.com/jgaltidor/varj_rocq/releases). A new major version means that the calculus or what the theorems say changed; a minor version, that names or proofs in `theories/` changed, or that there is new material; a patch version, only small fixes.

## Unreleased

### Added

- `docs/related.md` compares this development with other formalizations of Featherweight Java, wildcards and definition-site variance, and explains why the unsoundness Amin and Tate found in Java's wildcards doesn't arise in VarJ.

## [1.2.1] - 2026-12-29

A fix to the `/walkthrough` skill. The calculus, the theorems and the proofs are the same as in 1.2.0.

### Fixed

- When `/walkthrough` switched VsRocq to Continuous mode, the goals could disappear from the **Rocq Goals** tab until you clicked in the `.v` file. It now moves the cursor away and back after switching, which brings them back.
- The troubleshooting list in `docs/stepping-through-proofs.md` says to click in the `.v` file when the goals disappear, and to reload the window only if that doesn't help.

## [1.2.0] - 2026-12-29

Type soundness as a single theorem, an example that shows what VarJ adds, and walkthroughs that explain the encoding.

VarJ's rules, progress and subject reduction are the same as in 1.1.1.

### Added

- `type_soundness`: a well-typed closed expression never gets stuck, however many steps it takes. It follows from progress and subject reduction, with `steps`, the reflexive, transitive closure of `step`. `/walkthrough soundness` starts with it.
- `examples/box/BoxRun.v` types and runs a call that VarJ accepts and Java rejects: it passes a `Box<Cell<Dog>>` where a `Box<Cell<? extends Animal>>` is expected, which takes definition-site variance (`Box` is covariant) and a wildcard (`Cell` is invariant) together, and the method called captures the wildcard. The example's class table now has the five classes this needs. `make example` checks it.
- `make example-edit` builds the `Box` example in a folder where an editor can open it, since its files show errors where they are. `/walkthrough the Box program` uses it, and the devcontainer refreshes that folder, if it exists, when VS Code attaches.
- `docs/encoding.md`, a one-page guide to how Java types and the paper's notation look in the proof states. `/walkthrough` now starts with a table of the encodings in the lemma's premises and conclusion, and links the papers it mentions.
- The devcontainer has `poppler-utils`, so Claude Code can read the papers that `scripts/fetch-references.sh` downloads. Rebuild the container to get it.

### Fixed

- On GitHub, type arguments such as the `<Object>` of `Box<Object>` were missing from parts of the docs, among them the counterexamples in `docs/references.md`.
- `_CoqProject` and the README listed `TypingSubst.v` after `LookupFacts.v` and `MatchFacts.v`, which import it, although they're described as being in dependency order.

### Removed

- Three unused lemmas: `subst_close_rcv`, `pack_pack'` and `vle_refl`. With the two added, there are 418 lemmas.

## [1.1.1] - 2026-12-28

Fixes to the `/walkthrough` skill. The calculus, the theorems and the proofs are the same as in 1.1.0.

### Fixed

- `/walkthrough` could conclude that it couldn't move the editor's cursor, and leave it where it was at each step, because VS Code's `code` command was missing from Claude Code's `PATH`. It now finds the command itself, checks that it can reach the VS Code window, and says so when it can't.
- `scripts/proof-states.sh` skipped lines that end with a closing brace, such as `exact (H (S i) x Hx). }` in `all_or_step`.
- `/walkthrough sd_ftype` stopped before the variance argument, which is in `ftype_vargs`; it now goes on into that lemma.
- `progress_holds` is written on several lines, so stepping through it shows its goal.
- Three comments in `inv_field` had lost a `/\` and a line break. Its introduction now says why it doesn't need TameFJ's assumption Δ ⊢ Δ' ok.

## [1.1.0] - 2026-12-28

VarJ's rules and the soundness theorems are the same as in 1.0.0. This release makes the development easier to read and to learn from.

### Changed

- W-Cls and W-Meth (`class_ok`, `method_ok`) are records with one named field per premise, such as `class_fields_mono` and `meth_override`.
- Proofs refer to the parts of definitions and lemmas by name instead of by position. The parts of `CT_ok` have names (`CT_method_ok`, `CT_acyclic`, `CT_fields_nodup`), and each mutual lemma has a corollary per part (`sd_subst` ... `st_subst` for `sub_subst`, for example). The number of lemmas goes from 394 to 419.
- The main renaming and substitution lemmas have comments with their numbers in the papers.
- Renamed definitions, along with the lemmas named after them:

  | 1.0.0 | 1.1.0 |
  |---|---|
  | `out`, `osize`, `argsz`, `glen` | `out_ctx`, `out_size`, `args_size`, `grp_len` |
  | `oP`, `eP`, `ob`, `eocc` | `bnd_prop`, `entry_prop`, `bnd_occurs`, `entry_occurs` |
  | `veqb` | `is_inv` (tests only for invariance) |

### Added

- The `/walkthrough` skill, which guides a reader through a proof with Claude Code, can resume after a restart, offers VsRocq's Continuous mode, answers questions about anything in the proof, and links tactics to the Rocq manual.
- [What mechanizing VarJ found](docs/findings.md) explains why the rules changed and not the syntax.
- [Stepping through the proofs](docs/stepping-through-proofs.md) covers Continuous mode and arranging the goals pane.
- The Zenodo DOI, in the README and `CITATION.cff`.

## [1.0.0] - 2026-12-20

The first release: progress and subject reduction for VarJ, proved in Rocq 9.2 for every well-formed class table. The class table `CT` is the only axiom.

[1.2.1]: https://github.com/jgaltidor/varj_rocq/compare/v1.2.0...v1.2.1
[1.2.0]: https://github.com/jgaltidor/varj_rocq/compare/v1.1.1...v1.2.0
[1.1.1]: https://github.com/jgaltidor/varj_rocq/compare/v1.1.0...v1.1.1
[1.1.0]: https://github.com/jgaltidor/varj_rocq/compare/v1.0.0...v1.1.0
[1.0.0]: https://github.com/jgaltidor/varj_rocq/releases/tag/v1.0.0
