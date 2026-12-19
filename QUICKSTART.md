# Quick start

This guide gets you from a fresh clone to stepping through proofs and adding your own lemmas. For background on VarJ, see the [README](README.md).

## 1. Get Rocq

Pick one of these options.

**VS Code devcontainer (recommended).** Install Docker and the VS Code *Dev Containers* extension. Open the repository folder and run **Dev Containers: Reopen in Container**. The first build takes a few minutes, longer on Apple Silicon, where the amd64 image runs under emulation. You get Rocq 9.2, the VsRocq extension with its language server, and Claude Code (see step 4). When the container is created, it compiles every file, so the proofs open ready to step through.

**Docker only.** No setup beyond Docker:

```sh
docker run --rm -v "$PWD":/w -w /w rocq/rocq-prover:9.2 make check
```

On Apple Silicon, add `--platform linux/amd64`.

**Local install.** Install Rocq 9.2 or later, for example with `opam install rocq-prover` or `brew install rocq`. For editor support, also install the `vsrocq-language-server` opam package and the VsRocq extension.

## 2. Build and check

```sh
make          # compile every file
make check    # compile, then verify which assumptions the lemmas rely on
```

A successful `make check` ends with a line like:

```
Checked 11 lemmas; assumptions used: CT Object context_movement weakening_subtyping
```

`CT` and `Object` are global parameters of the calculus (the class table and the root class). `weakening_subtyping` and `context_movement` are the two lemmas that are still unproven.

## 3. Step through a proof

Open `VarJ_Lemmas.v` in VS Code, click just after a tactic in the proof of `inversion_field`, and press → (**Rocq: Interpret to point**) at the top right of the editor, or <kbd>Alt</kbd>+<kbd>→</kbd> (<kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>→</kbd> on a Mac). The first step opens the **Rocq Goals** tab beside the editor, which shows the goals and hypotheses at that point; ↓ and ↑ step forward and backward one command. The proof goes by induction on the typing derivation: the field-access rule is the base case, and the subsumption rule is the inductive case.

If tactic proofs are new to you, start with `value_wide_from_forall` in `VarJ_Syntax.v` instead: its comments explain how to read a proof backward, from the goal, and give the goal at each step. [Stepping through the proofs](docs/stepping-through-proofs.md) has the buttons and keys, how to step outside the devcontainer (CoqIDE, Proof General), and what to do if the goals don't show.

To see what a result depends on, add this after it and step over it:

```coq
Print Assumptions inversion_field.
```

## 4. Let Claude walk you through a proof (optional)

<a id="walkthrough"></a>If you use [Claude Code](https://claude.com/claude-code), this repository includes a skill, [`/walkthrough`](.claude/skills/walkthrough/SKILL.md), in which Claude guides you through a proof one step at a time: the tactic, the proof state before and after it, and why the step is there. It's easiest in the devcontainer, which installs Claude Code:

1. Open Claude in the container: click the Claude button in VS Code, which opens the Claude Code panel, or run `claude` in VS Code's terminal (<kbd>Ctrl</kbd>+<kbd>&#96;</kbd>). The first time, it asks you to log in; the login is kept in a Docker volume, so you won't be asked again when the container is rebuilt.
2. Type `/walkthrough` and Claude asks which proof you'd like and what you already know, or name a proof: `/walkthrough value_wide_from_forall`, `/walkthrough inversion_field`. You can also just ask, say, "walk me through the proof of var_leq_trans".
3. Say "next" to go on, or ask about anything along the way. At each step, Claude moves your editor's cursor to the end of the step (when it runs in VS Code) and tells you which button to press, usually → (**Interpret to point**) at the top right of the editor, so the **Rocq Goals** tab shows the state it's explaining.

**What's clickable.** Locations that Claude writes, such as `VarJ_Lemmas.v:58`, are links: click one in the Claude Code panel, or <kbd>Ctrl</kbd>+click it (<kbd>Cmd</kbd>+click on a Mac) in the terminal, to open the file at that line, for example to go back to an earlier step. Claude moves your cursor without asking; tell it if you'd rather it didn't. Buttons it names, such as →, are at the top right of the editor, not in Claude's output.

Outside the devcontainer, you need Claude Code and either Docker or Rocq; run `claude` in the repository's folder.

Claude gets the proof states from Rocq with [`scripts/proof-states.sh`](scripts/proof-states.sh), never from memory. You can run it yourself: `scripts/proof-states.sh VarJ_Lemmas.v inversion_field` prints the state after each line of that proof. It uses `rocq` if it's installed, and the `rocq/rocq-prover:9.2` Docker image if not.

## 5. Find your way around

Read the files in dependency order. Each one builds on the ones before it:

1. `VarJ_Env.v`: names (atoms) and environments as ordered association lists.
2. `VarJ_Syntax.v`: types, expressions, and class tables. Start with the `typ` and `exp` inductives.
3. `VarJ_OpenClose.v`, `VarJ_Substitution.v`: locally nameless binders. A bound type variable `t_bvar i j` is the j-th parameter of the i-th enclosing binder.
4. `VarJ_Variance.v`: the variance lattice and the variance of a type position.
5. `VarJ_Lookup.v`, `VarJ_Subtyping.v`, `VarJ_Wellform.v`: auxiliary judgments.
6. `VarJ_Typing.v`, `VarJ_Reduction.v`: the type system and operational semantics.
7. `VarJ_Lemmas.v`: metatheory.

## 6. Add a lemma

1. Add it to the appropriate file (metatheory goes in `VarJ_Lemmas.v`), and import modules with `From VarJ Require Import ...`.
2. Run `make check`. If the lemma depends on something unproven, the check fails and names it.
3. If you finish proving `weakening_subtyping` or `context_movement`, remove it from `ALLOWED` in `scripts/check_assumptions.sh`, so the check keeps it proven.

Conventions to follow:

- Judgments over lists are written as separate `wide_*` judgments (for example `wide_typing`), not with `In`-based premises.
- Follow each new judgment with `#[global] Hint Constructors <name> : core.` Be careful with hints that can apply themselves forever: `eauto` loops on them.
- The variance orderings are written `(v1 < v2)%var` and `(v1 <= v2)%var`.

## 7. Before you push

CI runs `make check` on Rocq 9.2 for every push to `main` and every pull request. The build should produce no warnings, so treat any new warning as something to fix.
