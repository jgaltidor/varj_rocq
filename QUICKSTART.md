# Quick start

This guide gets you from a fresh clone to stepping through proofs and adding your own lemmas. For background on VarJ, see the [README](README.md).

## 1. Get Rocq

Pick one of these options.

**VS Code devcontainer (recommended).** Install Docker and the VS Code *Dev Containers* extension. Open the repository folder and run **Dev Containers: Reopen in Container**. The first build takes a few minutes, longer on Apple Silicon, where the amd64 image runs under emulation. You get Rocq 9.2, the VsRocq extension with its language server, and Claude Code (see step 4). Each time VS Code connects to the container, it runs `make`, so the proofs open ready to step through. That includes after you build on your own machine: `make` notices compiled files that this Rocq can't load and rebuilds them.

**Docker only.** No setup beyond Docker:

```sh
docker run --rm -v "$PWD":/w -w /w rocq/rocq-prover:9.2 make check
```

On Apple Silicon, add `--platform linux/amd64`. To only check the proof, `./verify.sh` (step 2) runs the image for you.

**Local install.** Install Rocq 9.2 or later, for example with `opam install rocq-prover` or `brew install rocq`. For editor support, also install the `vsrocq-language-server` opam package and the VsRocq extension.

## 2. Build and check

```sh
make          # compile every file
make check    # compile, then verify which assumptions the lemmas rely on
```

A successful `make check` ends with a line like:

```
Checked 418 lemmas; assumptions used: CT
```

`CT`, the class table, is the development's only axiom: every lemma, including the soundness theorems `progress_holds` and `subject_reduction_holds` in `theories/Soundness.v`, is proved for any class table that `CT_ok` says is well formed. Nothing is `Admitted`. `make example` checks that a class table with real classes can be well formed, so the theorems aren't vacuous; see [`examples/`](examples/README.md).

To check everything in one go, run `./verify.sh`. It builds from scratch in a temporary copy, runs `make check` and `make example`, and re-checks the compiled proofs with `rocqchk`, Rocq's standalone proof checker (`make verify` does the same in place). It uses `rocq` if it's on the `PATH`, as in the devcontainer or after a local install, and otherwise the `rocq/rocq-prover:9.2` Docker image.

## 3. Step through a proof

Open `theories/Inversion.v` in VS Code, click just after a tactic in the proof of `inv_field`, and press → (**Rocq: Interpret to point**) at the top right of the editor, or <kbd>Alt</kbd>+<kbd>→</kbd> (<kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>→</kbd> on a Mac). The first step opens the **Rocq Goals** tab beside the editor, which shows the goals and hypotheses at that point; ↓ and ↑ step forward and backward one command. The lemma is TameFJ's Lemma 32, inversion for field access. The proof goes by induction on the typing derivation: the field-access rule T-Field is the base case, and the subsumption rule T-Subs is the inductive case; the other rules can't type a field access (`all: try discriminate`). Its comments say what each step does and give the goal at the main points.

If tactic proofs are new to you, start with `value_new_cons` in `theories/Syntax.v` instead: its comments explain how to read a proof backward, from the goal, and give the goal at each step. Two more short proofs are commented the same way: `vsub_trans` in `theories/MatchFacts.v` (case analysis and `inversion`) and `all_or_step` in `theories/Soundness.v` (induction on a list). For the soundness theorems themselves, the comments in `theories/Soundness.v` give the plan of `sr_gen` (subject reduction) and `progress_gen` (progress) and say what each case handles, without going tactic by tactic.

Without an editor, `scripts/proof-states.sh FILE LEMMA` prints the state after each line of a proof, such as `scripts/proof-states.sh theories/Inversion.v inv_field`. It uses `rocq` if it's installed, and the `rocq/rocq-prover:9.2` Docker image if not. [Stepping through the proofs](docs/stepping-through-proofs.md) has the buttons and keys, how to step outside the devcontainer (CoqIDE, Proof General), and what to do if the goals don't show.

If the types in the goals are hard to read, see [Reading the encoding](docs/encoding.md), one page that shows how Java types and the papers' notation look in Rocq.

To see what a result depends on, add this after it and step over it:

```coq
Print Assumptions inv_field.
```

## 4. Let Claude walk you through a proof (optional)

<a id="walkthrough"></a>If you use [Claude Code](https://claude.com/claude-code), this repository includes a skill, [`/walkthrough`](.claude/skills/walkthrough/SKILL.md), in which Claude guides you through a proof one step at a time: the tactic, the proof state before and after it, and why the step is there. It starts with a table that explains the notation in the lemma's premises and conclusion. For a lemma from TameFJ or the dissertation, it also gives the paper's statement in that paper's notation and says how the Rocq version encodes it. It's easiest in the devcontainer, which installs Claude Code:

1. Open Claude in the container: click the Claude button in VS Code, which opens the Claude Code panel, or run `claude` in VS Code's terminal (<kbd>Ctrl</kbd>+<kbd>&#96;</kbd>). The first time, it asks you to log in; the login is kept in a Docker volume, so you won't be asked again when the container is rebuilt.
2. Type `/walkthrough` and Claude asks which proof you'd like and what you already know, or name a result in words or a proof by its lemma name: `/walkthrough variance transitivity` (a short first proof), `/walkthrough the Box program` (a call that needs both kinds of variance, and why it's safe), `/walkthrough inv_field`. You can also just ask, say, "walk me through the proof of vsub_trans".
3. Say "next" to go on, or ask about anything along the way. At each step, Claude moves your editor's cursor to the end of the step (when it runs in VS Code) and tells you which button to press, usually → (**Interpret to point**) at the top right of the editor, so the **Rocq Goals** tab shows the state it's explaining. If VsRocq isn't already in Continuous mode, in which the tab follows the cursor and there's no button to press, it starts by recommending it; say yes and, in the devcontainer, it switches the setting for you (ask it to switch back at any time). [Manual and Continuous modes](docs/stepping-through-proofs.md#manual-and-continuous-modes) says how to do it yourself.

![A walkthrough of vsub_trans in the devcontainer: the editor's cursor is after inversion H1. on line 31 of theories/MatchFacts.v, the Claude Code panel explains that step with the proof state before and after it, and the Rocq Goals tab shows the same state](docs/images/walkthrough.png)

**Asking and getting around.** Say any of these at any step, in these words or your own:

| Say | Claude |
|---|---|
| "what is `ST_Tran`?", "what does `eapply` do?", "why this step?" | shows the definition, explains it or links to the Rocq manual, then carries on from the same step |
| "next" | goes to the next step |
| "back" | returns to the previous step |
| "next case" | skips to the next case of the proof |
| "skip to the Inv case", "skip to line 56" | goes to that place, and says briefly what it skipped |
| "summarize the rest" | explains the remaining steps in a few lines and finishes |
| "stop" | finishes here, with a line for resuming later |

**When you're done.** There's nothing to save or close. Run `/clear` before the next proof or another task: otherwise the whole walkthrough stays in the conversation and uses tokens with every message, and the next one doesn't need it. Claude ends by suggesting what to try next, as a command to paste after `/clear`. If it switched VsRocq to Continuous mode, that stays on in the container; say "switch back to Manual" to undo it.

**What's clickable.** Locations that Claude writes, such as `theories/Inversion.v:114`, are links: click one in the Claude Code panel, or <kbd>Ctrl</kbd>+click it (<kbd>Cmd</kbd>+click on a Mac) in the terminal, to open the file at that line, for example to go back to an earlier step. Claude moves your cursor without asking; tell it if you'd rather it didn't. If it can't reach your VS Code window, it says so and gives the line to click on instead. Buttons it names, such as →, are at the top right of the editor, not in Claude's output.

**If VS Code restarts mid-walkthrough.** Nothing is lost: Rocq rebuilds a proof state from the file whenever you press → again (or, in Continuous mode, click in the proof). Each step ends with a line such as `` Resume later: `/walkthrough sd_ftype from theories/LookupFacts.v:434` ``; paste it into a new conversation (after `/clear`, which keeps the conversation small), or tell the old one you're back, and Claude moves your cursor to that step. If Rocq then reports a lemma that exists as "not found", its server still has old compiled files loaded: run **Developer: Reload Window** from the Command Palette (<kbd>Ctrl</kbd>+<kbd>Shift</kbd>+<kbd>P</kbd>).

Outside the devcontainer, you need Claude Code and either Docker or Rocq; run `claude` in the repository's folder.

Claude gets the proof states from Rocq with [`scripts/proof-states.sh`](scripts/proof-states.sh), never from memory. You can run it yourself: `scripts/proof-states.sh theories/Inversion.v inv_field` prints the state after each line of that proof. It uses `rocq` if it's installed, and the `rocq/rocq-prover:9.2` Docker image if not.

## 5. Find your way around

The files are in `theories/`. Read them in dependency order (the order of `_CoqProject`); each builds on the ones before it:

1. `Syntax.v`: types and expressions. A type variable is a de Bruijn index, and an existential type `TEx D C Ts` (∃D.C\<Ts>) binds the whole group `D` at once: inside it, index `i < length D` is the `i`-th variable of `D`. `ren` and `subst` rename and substitute in parallel; `up n σ` lifts a substitution under a group of `n` variables.
2. `ClassTable.v`, `Variance.v`, `Subtyping.v`, `Lookup.v`, `Wellform.v`: the class table and the auxiliary judgments. A context is a list of groups (`ctx = list rng`), innermost first.
3. `Typing.v`, `Reduction.v`: the type system and operational semantics. `typing G Γ e T Ds` also outputs the groups `Ds` that typing `e` opened (wildcard capture).
4. `SubtypingFacts.v` to `MethodBody.v`: the metatheory, roughly in the order of TameFJ's soundness appendix ([docs/references.md](docs/references.md) maps each paper lemma to its Rocq name).
5. `InvkFacts.v`, `Soundness.v`: the method-call cases, then progress, subject reduction and type soundness.

[docs/findings.md](docs/findings.md) summarizes what the mechanization found in the paper proofs and how the encoding differs from the papers. [docs/rules.md](docs/rules.md) says how each paper rule is encoded and where the encoding deviates from the paper, the notation table in [docs/references.md](docs/references.md#notation-paper-to-rocq) maps TameFJ's and the dissertation's symbols and rule names to the Rocq ones, and [docs/roadmap.md](docs/roadmap.md) says how the main proofs go.

## 6. Add a lemma

1. Add it to the file whose definitions it's about, or to a new file listed in `_CoqProject` after the files it imports, and import modules with `From VarJ Require Import ...`.
2. Run `make check`. If the lemma depends on anything but `CT`, such as an `Admitted` lemma, the check fails and names it.

Conventions to follow:

- Judgments over lists put each element's judgment in its own premise indexed by position, `forall i x, nth_error xs i = Some x -> ...`, so that Rocq's induction principle gives an induction hypothesis for it.
- Lemmas that need facts about the class table take them as section hypotheses (`Hypothesis Hct : CT_ok.`); `ClassTableFacts.v` derives the narrower facts (`CT_super_closed Hct` and so on).
- Use the named parts of definitions and lemmas rather than positions: the record fields of `class_ok` and `method_ok` (`class_super_ok`, `meth_override`, ...), the `CT_*` lemmas of `ClassTableFacts.v`, and the per-part corollaries of mutual lemmas (`st_subst` rather than `proj2 (proj2 (proj2 (sub_subst Hsc)))`).
- See "Working on the proofs" in [docs/roadmap.md](docs/roadmap.md) for pitfalls, such as a hidden implicit-type mismatch on `length D`.

## 7. Before you push

CI runs `make check` and `./verify.sh` on Rocq 9.2 for every push to `main` and every pull request. The build should produce no warnings, and CI fails if it prints any.
