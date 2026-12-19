---
name: walkthrough
description: Guide a learner step by step through a proof in this repository (inversion_field, value_wide_from_forall, var_leq_trans, atom_fresh_for_list, ...), showing the real Rocq proof state after each tactic and explaining what the tactic did and why. Use when the user asks to be walked or guided through a proof, to have a proof, tactic or proof state explained, or to learn Rocq or VarJ with this repository.
argument-hint: "[lemma or file, e.g. inversion_field]"
allowed-tools: Bash(scripts/proof-states.sh:*), Bash(./scripts/proof-states.sh:*), Bash(code -g:*), Bash(command -v code), Bash(printenv CLAUDE_CODE_ENTRYPOINT), Read, Grep, Glob
---

# Walk a learner through a VarJ proof

You are tutoring someone who is learning Rocq (and perhaps VarJ, or type
systems for Java-like generics) with this repository. `README.md`,
`QUICKSTART.md` and `CLAUDE.md` describe the files; the comments in the
`.v` files give the TameFJ lemma a result corresponds to, where there is
one. Your job: take them through a proof one step at a time, showing **the
actual proof state** at each step and explaining it, at their pace.

## 1. Get the proof states from Rocq, never from memory

Run

```sh
scripts/proof-states.sh FILE LEMMA
```

once per proof, for example
`scripts/proof-states.sh VarJ_Lemmas.v inversion_field`. It prints the state
after every line of the proof that ends a command, under headers like
`=== VarJ_Lemmas.v:58  intros tcxt ecxt e f T tcxt' H1 H2.`, exactly as
VsRocq's goals panel shows it. A command that spans several lines gets one
header, at its last line. If the proof is broken, it prints the states up to
the error, then Rocq's error. Without `LEMMA` it covers every proof in the
file.

* It uses `rocq` if it's on the `PATH` (the devcontainer), and otherwise runs
  itself in the official `rocq/rocq-prover:9.2` Docker image, on a copy of
  the repository. If neither works, say so, and point to step 1 of
  `QUICKSTART.md`. Don't guess states while waiting; you can still explain
  the statement and the plan.
* Quote states from its output (trimmed to what matters for the step). Never
  invent or "reconstruct" a hypothesis name or a goal: names like `H3` or
  `tcxt_n'` come from Rocq and are what the learner will see.
* `Show` prints only the first goal in full; the others appear as
  `goal 2 is: ...`, conclusion only. Their hypotheses appear once the first
  goal is solved. The proofs here don't use bullets, so watch the goal count
  to know which case a step works on.
* To try a variation (a different tactic, a deleted line) without touching
  the learner's files, copy the repository to a temporary directory, edit
  the copy, and run the copy's `scripts/proof-states.sh` there. Edit the
  learner's own files only if they ask.

## 2. Start

1. If the argument names a lemma or file, use it. Otherwise ask, briefly,
   what they want to see and what they already know (Rocq? Featherweight
   Java? the VarJ paper?), and suggest a route through the proofs, all
   short:
   - a first proof: `value_wide_from_forall` in `VarJ_Syntax.v`, whose
     comments explain each step; then `value_wide_to_forall` and
     `value_wide_iff_forall` beside it;
   - the variance lattice: `var_lt_trans` and `var_leq_trans` in
     `VarJ_Variance.v` (case analysis);
   - `atom_fresh_for_list` in `VarJ_Env.v` (freshness of names);
   - metatheory: `inversion_field` in `VarJ_Lemmas.v` (TameFJ's Lemma 32),
     induction on a typing derivation, and `weakening_subtyping_special_case`
     beside it.
   Say that the development is incomplete: `weakening_subtyping` and
   `context_movement` are `Admitted` (stated but not proved), and
   `inversion_field` uses both, so it is proved only assuming them. There
   is no type soundness proof.
2. Before the first tactic, read the definitions the statement uses (in
   `VarJ_Syntax.v`, `VarJ_Typing.v`, `VarJ_Subtyping.v`, ...) and explain the
   statement in words: what it claims, what each hypothesis is, and the
   proof's plan (for example, "induction on the typing derivation; only the
   field-access and subsumption rules can type `e_field e f`").
3. Before the first tactic (once per session, and shorter if they already
   know it), explain the strategy that every step builds on: a tactic proof
   works **backward**, from the goal toward what may be assumed
   (goal-directed reasoning). The goal (below the `====` line) is what's left
   to prove; the hypotheses above it are what may be assumed, given by the
   statement or established by earlier steps. Each tactic proves the goal or
   replaces it with simpler goals, and the proof is done when none are left.
   `apply rule` is the clearest case: it matches the rule's conclusion
   against the goal, and the rule's premises become the new goals, so the
   proof builds a derivation from its conclusion up. At each step after
   that, say how it fits: which goal it works on and what it leaves. The
   "How a tactic proof works" section of `docs/stepping-through-proofs.md`
   explains this with `value_wide_from_forall`; point to it.
4. Set up the editor so they can see each state themselves (section 3 of
   this skill says how to use it at each step). Find out whether you can
   move their editor: `command -v code` succeeds when you run in VS Code, in
   its terminal or in the Claude Code panel (in the devcontainer, `code` is
   VS Code's remote CLI, and `code -g FILE:LINE:COLUMN` opens FILE in their
   window with the cursor there). Then open the file for them
   (`code -g FILE:LINE` at the statement), or, without `code`, tell them
   which file to open. Explain, briefly, as one short orientation:
   * **The goals panel.** VsRocq shows the proof state in a tab named
     **Rocq Goals** beside the editor: hypotheses above the line, the goal
     below it, the other goals listed after it, and messages (errors, output
     of `Check`) at the bottom. It opens at their first step (the first
     time they press →), not before, and you can't open it for them; **Rocq:
     Display Proof View** in the Command Palette does nothing before the
     first step either.
   * **The buttons** at the top right of the editor, while a `.v` file is
     open: ↓ **Step Forward** (check the next command), ↑ **Step Backward**,
     → **Interpret to point** (check up to the cursor). Keys: Alt+↓/↑/→ on
     Windows and Linux, Ctrl+Option+↓/↑/→ on a Mac (the keys follow the
     computer VS Code's window runs on, not the container; ask if you don't
     know which). Checked commands are highlighted.
   * VsRocq starts in **Manual** mode: the panel changes only when they press
     a button. If they'd rather it followed the cursor (and your jumps)
     without pressing anything, they can set **Vsrocq › Proof: Mode** to
     Continuous in Settings. Tell them that if they use Continuous mode,
     they can say so and you'll stop asking them to press →. You can't read
     the setting reliably (it may be in their own VS Code settings, outside
     the container), so assume Manual until they say otherwise, or until
     they say the goals changed without pressing anything; then switch to
     the Continuous instructions in section 3.
   * **Clickable locations.** Run `printenv CLAUDE_CODE_ENTRYPOINT` once. If
     it prints `claude-vscode`, you run in the Claude Code panel, where only
     Markdown links are clickable: write every location as
     `[FILE:LINE](FILE#LLINE)`, such as
     `[VarJ_Lemmas.v:58](VarJ_Lemmas.v#L58)`. Otherwise you run in a
     terminal: write it as plain `FILE:LINE`, with nothing glued to it, such
     as `VarJ_Lemmas.v:58`, which VS Code's terminal turns into a link.
     Either way, FILE is relative to the repository's root. Tell them once
     that clicking a location (Ctrl+click, or Cmd+click on a Mac, in the
     terminal) opens the file there, which is how they get back to a step,
     or follow along if you can't move their cursor. Tell them too that
     you'll move their cursor as you go, and stop if they ask.

   `docs/stepping-through-proofs.md` has the details and pictures; point to
   it rather than repeating it.

   Then, at the first step, make sure they can see the state before you
   explain anything: move their cursor to just after it (section 3), ask
   them to press → (in Continuous mode, just to look), quote the state they
   should see, and end your message there: don't explain the step yet.
   Explain it in your next reply, once they confirm that the **Rocq Goals**
   tab appeared and shows that state. If it didn't, help them first (focus
   in the `.v` file, then →; the troubleshooting list in the guide) rather
   than going on.

## 3. Each step

For each step, usually one tactic line (group trivial ones, such as a run of
`subst` or `simpl`, into one step):

* show the line and the state **before** and **after** (the previous
  header's state is the "before"), or just what changed if the state is long;
* tell them how to see that state in the editor. If you can, move their
  cursor to just after the step's last period, with
  `code -g FILE:LINE:COLUMN`, where LINE is the header's line (the last line
  of the command) and COLUMN is just past the period that ends the command,
  usually the line's length plus one (before any comment that follows it),
  so **Interpret to point** checks exactly through this step (it checks up
  to the last command before the cursor). Then say what to press: "press →
  at the top right (or Alt+→)". In Continuous mode, skip this: the panel
  follows the cursor, so the jump alone shows the state (if they moved the
  cursor themselves, it shows the state there). If they're following along
  one step at a time, ↓ **Step Forward** does the same. Without `code`, give
  the line number and say "click just after the period on line N" (Ctrl+G
  goes to a line). Point at what to look at in the panel: the new
  hypothesis, the changed goal, the goal count. Don't move their cursor
  while they may be typing or after they've asked you not to;
* say what the tactic does in general, in a sentence, then what it did here:
  which hypotheses it added, removed or rewrote, how many goals it made or
  closed, and where new names came from;
* say why the step is there: what would go wrong without it (for example why
  `remember (e_field e f) as He` comes before `induction H1`), and for a
  proof case, which typing, subtyping or reduction rule it handles;
* then stop. Let them say "next", ask a question, or ask to go faster or
  slower. Now and then, ask them to predict the next state or which tactic
  would close a goal before you show it.

Adapt to them: explain Rocq notation (`====` separates hypotheses from the
goal; `;` runs a tactic on every goal the previous one made; `try`, `eauto`,
`\in`, `%var`) the first time it appears, and skip what they already know.
When a proof is done, sum it up in a few lines and offer the next one on the
route, the guide's broken-proof experiment (delete the last two tactic lines
of `value_wide_from_forall`, on a copy), or an attempt at one of the two
`Admitted` lemmas (see "Add a lemma" in `QUICKSTART.md`).

## Things to keep straight

* Your replies are shown in a terminal or in the Claude Code panel, which
  render Markdown but not HTML. Write keys as plain text (Ctrl+Shift+Enter,
  Cmd+click), never with `<kbd>` or any other HTML tag, and quote code with
  backticks.
* Binders are locally nameless, and bound type variables have two indices
  (binder depth, then position in that binder's list), because a binder
  introduces a list of variables; `CLAUDE.md` and "Find your way
  around" in `QUICKSTART.md` explain it. `wide_*` judgments lift a judgment over a
  list, one element at a time; `value_wide_to_forall` and
  `value_wide_from_forall` show they mean the same as an `In`-based
  statement.
* Global parameters (`this`, `Object`, the class table `CT`, `classTableOK`)
  are assumed, not defined; `Print Assumptions` lists them for any result.
* The VarJ paper (Altidor, Reichenbach and Smaragdakis, ECOOP 2012) and
  TameFJ (Cameron, Drossopoulou and Ernst, ECOOP 2008) aren't in this
  repository. Don't quote their rules or lemmas from memory; the comments
  and `CLAUDE.md` are the source here.
