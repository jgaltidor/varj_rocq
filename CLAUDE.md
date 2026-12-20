# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A Rocq (formerly Coq) encoding of **VarJ**, a Featherweight-Java-style calculus with definition-site variance annotations, use-site variance via existential types, and wildcard capture. Binders use the **locally nameless** representation (Aydemir et al., *Engineering Formal Metatheory*, 2008). The encoding is incomplete. Per the author's design notes (`git show dd6e750:archive/notes.txt`), work stopped once the encoding approach was validated, and parts would need refactoring before soundness proofs could be finished.

## Building

The code targets **Rocq 9.2**. It was ported from Coq 8.4, and the last Coq 8.4 version is commit `6f11afb`. Rocq is not installed on the host. Build inside the devcontainer (`.devcontainer/Dockerfile`: `rocq/rocq-prover:9.2` plus the `vsrocq-language-server` opam package for the VsRocq extension; amd64-only, so it runs emulated on Apple Silicon), or run a one-off build with:

    docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 make

`_CoqProject` lists the files in dependency order and maps the repo root to the logical path `VarJ`. `Makefile` is a thin wrapper that generates `Makefile.rocq` with `rocq makefile`.

- Build everything: `make`
- Check a single file and its dependencies: `make VarJ_Typing.vo`
- Build, then check which assumptions lemmas rely on: `make check`
- Clean: `make clean`

There are no tests. "Passing" means every `.v` file compiles and `make check` succeeds. `make check` (`scripts/check_assumptions.sh`) runs `Print Assumptions` on every lemma, and fails if any depends on something outside its `ALLOWED` list: the global parameters (`this`, `Object`, `CT`, `classTableOK`) and the two lemmas still `Admitted` in `VarJ_Lemmas.v` (`weakening_subtyping`, `context_movement`). When you prove one of those, remove it from `ALLOWED`. CI (`.github/workflows/build.yml`) runs `make check` on pushes to `main`, on pull requests, and weekly, against Rocq 9.2 (required) and `latest` (allowed to fail). The build should produce no warnings. `register-all` is turned off in `_CoqProject`, and any other warning is new.

### Rocq conventions used here

- Imports are qualified: `From VarJ Require Import VarJ_Syntax.` and `From Stdlib Require Import List.`
- Hints declared outside a section use `#[global] Hint ... : core.`, which keeps the Coq 8.4 behaviour where hints were visible to every file that imports the module.
- Type abbreviations in `VarJ_Syntax.v` use `Abbreviation`, not `Notation`. This keyword needs Rocq 9.2 or later.
- The variance orderings `<` and `<=` live in `variance_scope` (delimited by `%var`) and are opened only locally in `VarJ_Variance.v`. Elsewhere, write `(v1 < v2)%var`. `VarJ_Syntax.v` closes `nat_scope`, and that carries into importing files, so write `(1 < 2)%nat` or open `nat_scope` where you need numbers.
- `QUICKSTART.md` is the human-facing setup and tour. Keep it in sync when the build or layout changes. Its step 4 has the `<a id="walkthrough">` anchor that the README's `> [!TIP]` box ("Learn with Claude: `/walkthrough`", near the top) links to; if the step's number, the devcontainer setup or the skill's behaviour changes, update both, and don't rename the anchor.

## Architecture

All modules are flat in the repo root. The dependency chain, bottom to top:

1. **`VarJ_Env.v`**: names and environments, built only on the standard library. Atoms are `nat` (`==` is `Nat.eq_dec`, freshness via `list_max`). Environments are ordered association lists with `get` (first match), `binds`, `no_binds`, `dom` (`map fst`), and the `\in`/`\notin` notations. Keep environments as lists: rules depend on order, for example `combine (dom fds) es` in reduction, and opening binders with `dom tcxt`.
2. **`VarJ_Syntax.v`**: all syntax. It re-exports `VarJ_Env`, `List`, and `Arith`, so every other VarJ module just `Require Import VarJ_Syntax`. Key points:
   - Types are a mutual inductive: `typ` (existential `t_ext`, bound var `t_bvar level index`, free var `t_fvar`), `typ_n` (class type `n_typ C ts`), and `typ_b` (lower bound or `b_bot`). Bound variables are **two-indexed**: binder depth, then position within that binder's parameter list, because binders introduce lists of variables.
   - `typ_p` adds `p_inf` (inferred type argument). `typ_r` is an "opened" type body.
   - Class tables, method/field defs, and contexts (`cxt_t` for type variables with bounds, `cxt_e` for expression variables) are `Abbreviation`s over tuples and lists, not inductives.
   - Global assumptions (`Parameter`): `this`, `Object`, the class table `CT`, and, in `VarJ_Typing.v`, `classTableOK : CT_isOK CT`.
3. **Binder operations**: `VarJ_OpenClose.v` (`open_*` for each syntactic category, `*_with_names`, `fresh_list`, local closure `lc_t`, `bodies_*`) and `VarJ_Substitution.v` (`subst_*`, simultaneous substitution of name lists).
4. **`VarJ_Variance.v`**: the variance lattice (`covar`, `contravar`, `invar`, `bivar`, written `+`, `-`, `o`, and `*` in the paper), the transform/meet/join operators as both `*_op` functions and relational `Prop` wrappers, and the variance-of-a-type judgment `var_t`/`var_p`.
5. **Judgments**: `VarJ_Lookup.v` (`fields`, `ftype`, `mtype`, `mbody`), `VarJ_Subtyping.v` (`subtype_n`/`subtype_t`/`subtype_b`), `VarJ_Wellform.v` (`ok_t`, `ubound_t`, `ok_cxt_e`), `VarJ_Typing.v` (expression `typing`, which also outputs a context of opened existential variables, plus `method_typing`, `class_typing`, and `CT_isOK`), and `VarJ_Reduction.v` (`step`).
6. **`VarJ_Lemmas.v`**: metatheory lemmas (weakening, inversion). This file is the least complete.

### Conventions

- **`wide_*` judgments** lift a judgment pointwise over lists, for example `wide_ftype`, `wide_typing`, and `wide_var_lt`. The author chose these deliberately over `In`-based premises (see the design notes), so follow the same pattern when adding list-level rules.
- Every inductive judgment is followed by a `Hint Constructors`, and some get `Hint Extern` entries so `auto`/`eauto` can search them. Watch for cyclic hints: a past commit had to remove a lemma from the hint database because `eauto` looped.
- `Close Scope nat_scope` in `VarJ_Syntax.v` makes `*` mean the product type, not multiplication.

## Soundness proof references

The soundness proof is being rewritten in `theories/` (de Bruijn indices; it will replace the files described above). `docs/roadmap.md` says what's done, the next steps in order, the detailed plan for the next lemma, and practical notes on building and on pitfalls. Start there, and keep it up to date as steps are finished.

The proofs still to mechanize (progress, subject reduction, and the lemmas they need) exist on paper. `docs/references.md` maps them to this repo: TameFJ's soundness appendix (Cameron, Drossopoulou and Ernst, ECOOP 2008, full version) and Appendix B of the author's dissertation, which covers the variance reasoning TameFJ lacks. For each lemma it gives the number, page, dissertation `\label`, the Rocq definitions involved, and the Rocq status. It also covers paper-to-Rocq notation, the dissertation's Chapter 7 (Variance Soundness: which proof steps depend on variance, and a case-by-case skeleton for the field-lookup lemma), two gaps in the encoding that block those proofs (field shadowing isn't ruled out; `w_cls` checks only one choice of fresh names), and a suggested proving order. Read it before planning or writing a metatheory proof, and follow the paper proof's steps. Run `scripts/fetch-references.sh` to download both PDFs into the gitignored `references/` (never commit them: we don't hold their rights). In the dissertation, printed page = PDF page − 15. If `../dissertation/` is checked out (the author's private LaTeX source), `varj_proof.tex` there is Appendix B and is quicker to search than the PDF. When a lemma is proved or `Admitted`, update the status table in `docs/references.md`.

## Stepping through proofs and `/walkthrough`

- `docs/stepping-through-proofs.md` explains stepping through proofs in VsRocq (in and outside the devcontainer), CoqIDE and Proof General, starting with how to read a tactic proof backward, from the goal. Its button/key table comes from VsRocq v2.6.1's `client/package.json` and its animations link to that tag's `gif/`; recheck both if VsRocq changes them. `docs/images/codicons/` holds VS Code's Codicons (CC BY 4.0, recoloured grey; attribution in its README). Its "How a tactic proof works" section copies `value_wide_from_forall` (in `VarJ_Syntax.v`) word for word, and its broken-proof section quotes `make`'s error after deleting that proof's last two tactic lines (line 365 in the edited file); keep them in sync, and regenerate the error with the image (on a scratch copy) rather than editing it by hand.
- For readers without Claude, `value_wide_from_forall` explains in comments how to read a tactic proof, giving the goal at each point, and `atom_fresh_for_list` in `VarJ_Env.v` (the first proof in reading order) points to it.
- `scripts/proof-states.sh FILE [NAME]` prints the proof state after each line of a proof (it appends `Redirect "L<line>" Show.` to each proof line ending in a period, optionally followed by a one-line comment, in a temporary copy, so error line numbers stay right; on a one-line proof such as `Proof. auto. Qed.` it goes before `Qed.`; it passes `_CoqProject`'s `-Q`/`-R` and `-arg` options). It uses `rocq` or, without it, the `rocq/rocq-prover:9.2` image on a copy of the repository inside the container: installing `vsrocq-language-server` in the devcontainer pulls in `memprof-limits`, which recompiles Rocq, so the plain image's `.vo` files and the devcontainer's can't load each other. For the same reason the devcontainer runs `make clean && make` when it's created.
- The `/walkthrough` skill (`.claude/skills/walkthrough/SKILL.md`) uses it to guide a learner through a proof with the real states, and, when `code` (VS Code's remote CLI, available in the devcontainer from the terminal and from the Claude Code panel) is available, runs `code -g FILE:LINE:COLUMN` to put the learner's cursor just after each step so that **Interpret to point** shows that state; `QUICKSTART.md` step 4 describes it. It writes locations as Markdown links (`[FILE:LINE](FILE#LLINE)`) when `CLAUDE_CODE_ENTRYPOINT` is `claude-vscode` (the Claude Code panel, which makes only those clickable) and as plain `FILE:LINE` otherwise (VS Code's terminal links those). If a proof's text changes, nothing else needs updating: the skill reads states at run time.
- The image puts opam's `bin` (with `rocq` and `vsrocqtop`) on the `PATH` only through its entrypoint (`opam exec --`), which a devcontainer replaces, so `devcontainer.json` adds `/home/rocq/.opam/4.14.2+flambda/bin` through `remoteEnv` (VsRocq itself finds its server with `opam exec`). A test with `docker run` keeps the entrypoint, so it doesn't show this; if the image's OCaml switch changes, update that path.
- The devcontainer installs Claude Code (the VS Code extension, and the `claude` CLI in `postCreateCommand`), with its login in a Docker volume at `/home/rocq/.claude`. The image has no passwordless `sudo`, so the Dockerfile creates that folder as `rocq`, which makes a new volume start out owned by `rocq`.
- CI also checks that `scripts/proof-states.sh` prints the states of `value_wide_from_forall`.

## History

- `main` is the only branch. The early history was imported from SVN. An abandoned experiment with length-indexed vectors instead of lists was deleted: a single judgment form over lists of different lengths fits the encoding better.
- Commit `dd6e750` is the last one with `archive/`, which held design notes and pre-repo snapshots of the encoding.
