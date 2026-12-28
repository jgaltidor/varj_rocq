# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A Rocq (formerly Coq) mechanization of **VarJ**, a Featherweight-Java-style calculus with definition-site variance annotations, use-site variance via existential types, and wildcard capture, with complete proofs of **progress** and **subject reduction** (`progress_holds`, `subject_reduction_holds` in `theories/Soundness.v`). Type variables are **de Bruijn indices** with parallel substitution. The only axiom is the class table `CT`; nothing is `Admitted`.

This development replaced an earlier, unfinished locally nameless encoding (`VarJ_*.v` in the repository root, last present in commit `594931d`; its last Coq 8.4 version is `6f11afb`).

## Building

The code targets **Rocq 9.2** with only the standard library. Build with any of:

- the native opam switch `rocq-9.2` on the host (rocq-core 9.2.0 and rocq-stdlib 9.1.0, the versions in the image): `eval $(opam env --switch=rocq-9.2 --set-switch)`, then `make`. This is the fast way; a clean build takes about ten seconds;
- the devcontainer (`.devcontainer/Dockerfile`: `rocq/rocq-prover:9.2` plus the `vsrocq-language-server` opam package for the VsRocq extension; amd64-only, so it runs emulated on Apple Silicon);
- a one-off build: `docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 make`.

`.vo` files from one of these can't be loaded by another. `make` records which Rocq build compiled them in `.rocq-build` (gitignored: `uname -sm` and checksums of `rocq` and its `Prelude.vo`) and, when `rocq` is another build, cleans first, so a plain `make` works after switching.

`_CoqProject` lists the files of `theories/` in dependency order and maps `theories/` to the logical path `VarJ`. `Makefile` is a thin wrapper that generates `Makefile.rocq` with `rocq makefile`.

- Build everything: `make`
- Check a single file and its dependencies: `make theories/Typing.vo`
- Build, then check which assumptions lemmas rely on: `make check`
- Check that the theorems hold for the example class table in `examples/box/`: `make example`
- `check`, `example`, then re-check the compiled files with `rocqchk` (`scripts/check_kernel.sh`, which fails unless its summary lists only the axiom `CT`): `make verify`
- Check the proof from scratch, as a reader would: `./verify.sh` (in a temporary copy; uses `rocq` if it's on the `PATH`, else the `rocq/rocq-prover:9.2` image). The README's "Check the proof yourself" quotes its last lines; update them when its output or the lemma count changes much.
- Clean: `make clean`
- Check one file whose dependencies are built: `rocq compile -Q theories VarJ -w -register-all theories/File.v`

There are no tests. "Passing" means every `.v` file compiles and `make check` and `make verify` (which includes `make example`) succeed. `make check` (`scripts/check_assumptions.sh`) runs `Print Assumptions` on every `Lemma`, `Theorem`, `Corollary`, ... and fails if any depends on something outside its `ALLOWED` list, which is just `CT`. `make example` (`scripts/check_example.sh`) builds a temporary copy of `theories/` with `Parameter CT` replaced by `examples/box/table.v.in`, adds `examples/box/BoxOk.v` (which proves `CT_ok` for that table), and fails unless the soundness theorems for it have no assumptions left; it needs that exact `Parameter CT` line in `ClassTable.v`, and a change to `CT_ok` or to the rules may need `BoxOk.v` updated (`examples/README.md`). CI (`.github/workflows/build.yml`) runs `make check` and `./verify.sh` on pushes to `main`, on pull requests, and weekly, against Rocq 9.2 (required) and `latest` (allowed to fail). The build should produce no warnings, and CI fails on any with Rocq 9.2 (with `latest` it ignores them: newer releases add deprecation warnings, such as `rocq makefile`'s about `--rocq-package`). `register-all` is turned off in `_CoqProject`, and any other warning is new.

### Rocq conventions used here

- Imports are qualified: `From VarJ Require Import Syntax Typing.` and `From Stdlib Require Import List Arith Lia.`, followed by `Import ListNotations.`
- There are no hint databases; proofs name the lemmas and constructors they use.
- Shorthand inside a section uses `Local Abbreviation` (Rocq 9.2 or later), not `Let`, so that it matches other lemmas' terms syntactically.
- `QUICKSTART.md` is the human-facing setup and tour. Keep it in sync when the build or layout changes. Its step 4 has the `<a id="walkthrough">` anchor that the README's `> [!TIP]` box ("Learn with Claude: `/walkthrough`", near the top) links to; if the step's number, the devcontainer setup or the skill's behaviour changes, update both, and don't rename the anchor. Its step 2 quotes `make check`'s last line, with the number of lemmas checked; update it when that changes much.

## Architecture

All files are in `theories/`, in the order of `_CoqProject`:

1. **Definitions.** `Syntax.v` (types `TVar x` and `TEx D C Ts`, where `TEx` binds the whole group `D` at once; `ren`, `subst`, `up`, `pack`, `inst`, `cons_n`; expressions and values), `ClassTable.v` (class declarations, the class table `CT`, `VT` for a class's variances), `Variance.v`, `Subtyping.v` (≺: `sd`, `vsub`, ⊏: `se`, <: `st`, and `sdr`), `Lookup.v` (`fields`, `ftype`, `mtype`, `mbody`), `Wellform.v` (`ok_t` and friends), `Typing.v` (`typing G Γ e T Ds`, where `Ds` lists the groups that typing `e` opened; `matches`, `sift`, `keep`, `pinned`; method and class typing; `CT_ok`) and `Reduction.v` (`step`).
   - A context is a list of groups (`ctx = list rng`), innermost first; a range `rng` is a list of bound pairs (`option typ`, with `None` for ⊥).
2. **Metatheory**, roughly in the order of TameFJ's appendix: `SubtypingFacts.v`, `WellformFacts.v`, `UBound.v`, `WellformSubst.v`, `TypingFacts.v` (renaming and substitution), `ClassTableFacts.v` (what `CT_ok` gives), `LookupFacts.v` (subtype lifting; lookup under subtyping), `MatchFacts.v` (match is unique up to equivalence), `TypingSubst.v` (substitution preserves typing, restated), `Inversion.v`, `Closing.v`, `MethodBody.v`.
3. **Soundness.** `InvkFacts.v` (method calls on values: `invk_sr`, `invk_progress`) and `Soundness.v`.

`examples/` holds example class tables for `make example`. `trial/debruijn/` is the trial that chose the encoding.

### Conventions

- Judgments over lists put each element's judgment in its own premise indexed by position (`forall i x, nth_error xs i = Some x -> ...`), so Rocq's induction principle gives an induction hypothesis for it. A premise like `exists U, ... /\ typing ...` gets none.
- Lemmas that need facts about the class table take them as section hypotheses (`Hct : CT_ok`, or narrower ones such as `Hsc : super_closed`); `ClassTableFacts.v` derives the narrow ones (`CT_super_closed Hct`, ...). Outside the section, a lemma takes only the hypotheses its proof used, first; check with `About`.
- Refer to the parts of a definition or lemma by name, not by position (`proj2 (proj2 ...)`, `[_ [_ H]]`). `class_ok` and `method_ok` (W-Cls, W-Meth) are records with one field per premise (`class_super_ok`, `meth_override`, ...); `ClassTableFacts.v` names the parts of `CT_ok` (`CT_class_ok`, `CT_method_ok`, `CT_acyclic`, `CT_fields_nodup`, ...); and each mutual lemma has one corollary per part (`sd_subst` ... `st_subst` for `sub_subst`, likewise `sub_ren`, `sub_refine`, `ok_ren`, `ok_subst`, `lift_ok`, `ok_closed`). Give a new mutual lemma such corollaries too.
- Rule changes go through `docs/rules.md`, which records how each paper rule is encoded and every deviation from the paper (with the gap in `docs/references.md` that motivates it). `docs/findings.md` is the readable overview of the gaps, the deviations and lessons learned, linked from the README's Documentation section; when a gap or deviation is added or changed, update it too.

## Soundness proof references

`docs/roadmap.md` says how each part of the proof was done and has practical notes on building and on pitfalls (read them before writing proofs here: a hidden implicit-type mismatch on `length D`, sections, `cbn`). Keep it up to date.

The proof follows paper proofs. `docs/references.md` maps them to this repo: TameFJ's soundness appendix (Cameron, Drossopoulou and Ernst, ECOOP 2008, full version) and Appendix B of the author's dissertation, which covers the variance reasoning TameFJ lacks. For each lemma it gives the number, page, dissertation `\label`, and the Rocq name in `theories/` (its "Rocq" column names the definitions of the old encoding). It also lists the gaps found in the paper proofs while mechanizing (gaps 5–8 changed the statements or the rules). Run `scripts/fetch-references.sh` to download the PDFs (TameFJ's full version, the dissertation and FJ) into the gitignored `references/` (never commit them: we don't hold their rights). In the dissertation, printed page = PDF page − 15. If `../dissertation/` is checked out (the author's private LaTeX source), `varj_proof.tex` there is Appendix B and is quicker to search than the PDF.

## Stepping through proofs and `/walkthrough`

- `docs/stepping-through-proofs.md` explains stepping through proofs in VsRocq (in and outside the devcontainer), CoqIDE and Proof General, starting with how to read a tactic proof backward, from the goal. Its button/key table comes from VsRocq v2.6.1's `client/package.json` and its animations link to that tag's `gif/`; recheck both if VsRocq changes them. `docs/images/codicons/` holds VS Code's Codicons (CC BY 4.0, recoloured grey; attribution in its README). Its "How a tactic proof works" section copies `value_new_cons` (in `theories/Syntax.v`) word for word, and its broken-proof section quotes `make`'s error after deleting that proof's last two tactic lines (line 434 in the edited file); keep them in sync, and regenerate the error with Rocq 9.2 (on a scratch copy) rather than editing it by hand.
- For readers without Claude, `value_new_cons` explains in comments how to read a tactic proof, giving the goal at each point, and `inv_field` (`theories/Inversion.v`), `vsub_trans` (`theories/MatchFacts.v`) and `all_or_step` (`theories/Soundness.v`) are commented the same way, one tactic per line. Their comments quote real proof states: when one of these proofs changes, check them with `scripts/proof-states.sh`. `QUICKSTART.md` step 3 points to all four, with `inv_field` as a first metatheory proof, and to `scripts/proof-states.sh` for readers without an editor. `QUICKSTART.md` and the walkthrough skill use `theories/Inversion.v:114` (`inv_field`'s `remember` line) as an example location; update it if that line moves.
- `scripts/proof-states.sh FILE [NAME]` prints the proof state after each line of a proof (it appends `Redirect "L<line>" Show.` to each proof line ending in a period, optionally followed by a one-line comment, in a temporary copy, so error line numbers stay right; on a one-line proof such as `Proof. auto. Qed.` it goes before `Qed.`; it passes `_CoqProject`'s `-Q`/`-R` and `-arg` options). It uses `rocq` or, without it, the `rocq/rocq-prover:9.2` image on a copy of the repository inside the container: installing `vsrocq-language-server` in the devcontainer pulls in `memprof-limits`, which recompiles Rocq, so the plain image's `.vo` files and the devcontainer's can't load each other. For the same reason the devcontainer runs `make` when it's created and each time VS Code attaches (`postAttachCommand`): the folder is shared with the host, and `make` rebuilds if another Rocq build compiled the files.
- The `/walkthrough` skill (`.claude/skills/walkthrough/SKILL.md`) uses it to guide a learner through a proof with the real states, and, when `code` (VS Code's remote CLI, available in the devcontainer from the terminal and from the Claude Code panel) is available, runs `code -g FILE:LINE:COLUMN` to put the learner's cursor just after each step so that **Interpret to point** shows that state; `QUICKSTART.md` step 4 describes it. It writes locations as Markdown links (`[FILE:LINE](FILE#LLINE)`) when `CLAUDE_CODE_ENTRYPOINT` is `claude-vscode` (the Claude Code panel, which makes only those clickable) and as plain `FILE:LINE` otherwise (VS Code's terminal links those). It checks VsRocq's mode with `.claude/skills/walkthrough/proof-mode.sh status` (`continuous`, `manual`, or `unknown` when neither the repository's `.vscode/settings.json` nor the remote settings set it, since the learner's User settings can't be read from the container). Unless it's already Continuous, where the panel follows the cursor, it recommends that mode and, only if the learner agrees, switches with `.claude/skills/walkthrough/proof-mode.sh continuous` (or `manual`). To switch, that script writes `vsrocq.proof.mode` to VS Code's remote settings (`~/.vscode-server/data/Machine/settings.json`), which are in the container, outside the repository, and override the User setting there; it changes nothing if there are none. VsRocq 2.6.1 disables **Interpret to point** in Continuous mode (`enablement` in its `package.json`), so the skill never asks for it there; recheck that if VsRocq changes. It ends each step with a resume line (`/walkthrough LEMMA from FILE:LINE`) and, given one, resumes at that step after re-reading the states, so a walkthrough survives a restart of VS Code or the devcontainer in a new conversation; `QUICKSTART.md` step 4 says what to do after a restart. The learner moves around in plain words ("next", "back", "next case", "skip to ...", "summarize the rest", "stop"), and a walkthrough, finished or stopped early, ends with advice on `/clear`, Continuous mode and the next proof (the skill's "Moving around" and "Finishing"); `QUICKSTART.md` step 4 has the same list of words in a table, so keep the two in sync. If a proof's text changes, nothing else needs updating: the skill reads states at run time. Its "Tactic links" table, and the tactic index link in `docs/stepping-through-proofs.md`, point to the Rocq 9.2 manual (`refman` under `doc/V9.2.0`); recheck the addresses and their `#rocq:tacn.` anchors when moving to another Rocq version. Step 4 also shows `docs/images/walkthrough.png`, a screenshot of the skill at `inversion H1.` in `vsub_trans` (`theories/MatchFacts.v:31`); nothing checks it, so retake it if that proof or the skill's output changes much.
- The image puts opam's `bin` (with `rocq` and `vsrocqtop`) on the `PATH` only through its entrypoint (`opam exec --`), which a devcontainer replaces, so `devcontainer.json` adds `/home/rocq/.opam/4.14.2+flambda/bin` through `remoteEnv` (VsRocq itself finds its server with `opam exec`). A test with `docker run` keeps the entrypoint, so it doesn't show this; if the image's OCaml switch changes, update that path.
- The devcontainer installs Claude Code (the VS Code extension, and the `claude` CLI in `postCreateCommand`), with its login in a Docker volume at `/home/rocq/.claude`. The image has no passwordless `sudo`, so the Dockerfile creates that folder as `rocq`, which makes a new volume start out owned by `rocq`.
- CI also checks that `scripts/proof-states.sh` prints the states of `value_new_cons`.

## History

- `main` is the only branch. The early history was imported from SVN. An abandoned experiment with length-indexed vectors instead of lists was deleted: a single judgment form over lists of different lengths fits the encoding better.
- Commit `dd6e750` is the last one with `archive/`, which held design notes and pre-repo snapshots of the first encoding.
- Commit `594931d` is the last one with that first, locally nameless encoding (`VarJ_*.v`), which stopped before the soundness proof. `theories/` was written from scratch in December 2026 and replaced it.
