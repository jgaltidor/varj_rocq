---
name: walkthrough
description: Guide a learner step by step through a proof in this repository (value_new_cons, inv_field, vsub_trans, all_or_step, progress_holds, ...), showing the real Rocq proof state after each tactic and explaining what the tactic did and why. Use when the user asks to be walked or guided through a proof, to have a proof, tactic or proof state explained, or to learn Rocq or VarJ with this repository.
argument-hint: "[lemma or file, e.g. inv_field; optionally: from FILE:LINE]"
allowed-tools: Bash(scripts/proof-states.sh:*), Bash(make example-edit), Bash(./scripts/proof-states.sh:*), Bash(.claude/skills/walkthrough/goto.sh:*), Bash(printenv CLAUDE_CODE_ENTRYPOINT), Bash(.claude/skills/walkthrough/proof-mode.sh:*), Read, Grep, Glob
---

# Walk a learner through a VarJ proof

You are tutoring someone who is learning Rocq (and perhaps VarJ, or type
systems for Java-like generics) with this repository. `README.md`,
`QUICKSTART.md` and `CLAUDE.md` describe the files (all in `theories/`);
the comments in the `.v` files give the TameFJ or dissertation lemma a
result corresponds to, where there is one, and `docs/references.md` maps
them. Your job: take them through a proof one step at a time, showing **the
actual proof state** at each step and explaining it, at their pace.

## 1. Get the proof states from Rocq, never from memory

Run

```sh
scripts/proof-states.sh FILE LEMMA
```

once per proof, for example
`scripts/proof-states.sh theories/Inversion.v inv_field`. It prints the
state after every line of the proof that ends a command, under headers like
`=== theories/Inversion.v:114  remember (EField e f) as e0.`, exactly as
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
  `Heqe0` come from Rocq and are what the learner will see.
* `Show` prints only the first goal in full; the others appear as
  `goal 2 is: ...`, conclusion only. Their hypotheses appear once the first
  goal is solved. Bullets (`-`, `+`, `*`) start each case; the line
  `This subproof is complete, but there are some unfocused goals` means a
  case is done and the next bullet starts the next one. Many lines run
  several tactics joined by `;` (which runs the next tactic on every goal
  the previous one made); the script shows only the state after the whole
  line, so explain each tactic of such a line in turn.
* To try a variation (a different tactic, a deleted line) without touching
  the learner's files, copy the repository to a temporary directory, edit
  the copy, and run the copy's `scripts/proof-states.sh` there. Edit the
  learner's own files only if they ask.

## 2. Start

1. If the argument (or the learner's message) asks to resume, for example
   `sd_ftype from theories/LookupFacts.v:434`, follow "Resuming" (section 4)
   instead of the rest of this section. If the argument names a lemma or
   file, use it. If it names a result in words, map it to the lemma:
   - "soundness", "type soundness", "type safety": `type_soundness` in
     `theories/Soundness.v` (a well-typed expression never gets stuck),
     with `steps_typing` just above it. Both are short, and show how
     progress and subject reduction fit together; then offer
     `progress_holds` or `subject_reduction_holds` (`progress` and
     `subject_reduction` there state them);
   - "progress": `progress_holds`, with `progress_gen` and
     `invk_progress` (`theories/InvkFacts.v`) doing the work;
   - "preservation", "subject reduction", "type preservation":
     `subject_reduction_holds`, with `sr_gen` and `invk_sr`;
   - "substitution lemma": `typing_subst` in `theories/TypingSubst.v` (for
     types; very long, so offer its structure), or `typing_ren` in
     `theories/TypingFacts.v` for renaming;
   - "inversion": `inv_var`, `inv_new`, `inv_field`, `inv_invk` in
     `theories/Inversion.v`; start with `inv_field`;
   - "field inversion": `inv_field`;
   - "variance transitivity": `vsub_trans` in `theories/MatchFacts.v`;
   - "transitivity" of ≺: or of variance: `sd_trans`, `vsub_trans` in
     `theories/MatchFacts.v`;
   - "method body", "method typing": `mbody_typing` in
     `theories/MethodBody.v`;
   - "variance soundness", "subsumption", "safe subtyping": `sd_ftype`
     in `theories/LookupFacts.v` (fields), going on into `ftype_vargs`,
     which holds the variance argument, then `sd_mtype` (methods);
     "subtype lifting": `lift_ok`, or `lift_inst` for its use (both
     there). Before starting, explain the argument of Figure 7.1 of the
     dissertation in two or three sentences, from the "Dissertation,
     Chapter 7" section of `docs/references.md`: variance gives subtyping
     (subtype lifting), and subtyping gives subsumption (anything done with
     the supertype can be done with the subtype: read a field, call a
     method, pass it as an argument).
   - "the Box program", "the example", "run a program", "what is VarJ
     for": `examples/box/BoxRun.v`, following "The Box example" below.
   For anything else, including a paper lemma by name or number ("TameFJ
   Lemma 21", "uBound refines subtyping"), look it up in the lemma tables
   of `docs/references.md`, whose last column gives the Rocq name, or grep
   `theories/` for it; if several lemmas fit, list them and let the learner
   choose. Otherwise ask, briefly,
   what they want to see and what they already know (Rocq? Featherweight
   Java? the VarJ paper?), and suggest a route through the proofs:
   - a first proof: `value_new_cons` in `theories/Syntax.v`, whose
     comments explain each step (`inv_field`, `vsub_trans` and
     `all_or_step` are commented too, for readers without you: build on
     their comments rather than contradict them);
   - short ones: `vsub_trans` in `theories/MatchFacts.v` (case analysis
     with `inversion`), `all_or_step` in `theories/Soundness.v` (induction
     on a list);
   - what VarJ is for: the Box program (see "The Box example" below), a
     call that needs both kinds of variance and wildcard capture, for
     seeing the calculus at work before its proofs;
   - metatheory: `inv_field` in `theories/Inversion.v` (TameFJ's Lemma
     32), induction on a typing derivation, with `subsumes_subs` beside it;
   - variance (optional): `sd_ftype` in `theories/LookupFacts.v`, why
     variant subtyping is safe for fields (dissertation Lemma 18, Figure
     7.1); its comments follow the case table in `docs/references.md`.
     Follow it with `ftype_vargs`, just above it: `sd_ftype`'s own steps
     cover only SD-Super, which needs no variance, and its last step hands
     the SD-Var case, where variance is used, to `ftype_vargs`. At that
     step, say so and go on into `ftype_vargs` (states and all) unless the
     learner wants to stop; don't finish the walkthrough before offering it;
   - the top: `type_soundness` in `theories/Soundness.v`, which follows
     in a few lines from `subject_reduction_holds` and `progress_holds`
     there, which are also short because the case lemmas
     (`sr_gen`, `progress_gen`, and `invk_sr`, `invk_progress` in
     `theories/InvkFacts.v`) do the work. These are long; offer to walk
     through the structure and one case rather than every line.
   The development proves type soundness for every well-formed class
   table (`CT`, the only axiom); nothing is `Admitted`.
2. Before the first tactic, read the definitions the statement uses (in
   `theories/Syntax.v`, `theories/Typing.v`, `theories/Subtyping.v`, ...)
   and explain the statement in words: what it claims, what each
   hypothesis is, and the proof's plan (for example, "induction on the
   typing derivation; only T-Field and T-Subs can type `EField e f`").
   If the lemma comes from a paper (its comment or `docs/references.md`
   says which), also give the paper's form of the statement next to the
   Rocq one, in that paper's notation: TameFJ's for a TameFJ lemma (⊏⊏:,
   XS-Env, uBound), the dissertation's for a dissertation lemma (≺:,
   SE-Pack, ubound). Take the symbols and rule names from the "Notation:
   paper to Rocq" table in `docs/references.md`, which maps both papers'
   names to the Rocq ones, and say where the Rocq statement differs (a
   restated lemma, a deviation), citing `docs/rules.md` or the gap.
   Then teach the learner to read the whole first state: the conclusion,
   its premises, and the hypotheses already above the line. Don't assume
   that they know how the calculus is encoded. Quote the state, put the paper's
   notation next to it (and Java's, where there is a Java form), and
   explain each encoding **that appears in it**, and no others, taking the
   explanations from `docs/encoding.md`; then read the statement aloud in words,
   as "if (premises), then (conclusion)".
   For example:
   - `value_new_cons`: `ENew C Ts vs` is `new C<Ts>(vs)`, and `v :: vs` is
     a list; nothing else;
   - `vsub_trans`: `vsub G v T U` is Δ ⊢ v(T, U), with `Co`, `Contra`,
     `Inv` and `Bi` for +, −, o and *; `Some` waits for the step where it
     first appears;
   - `inv_field`: `TEx D C Ts`, the list of opened groups at the end of
     `typing`, and `subsumes` (the page works through this goal);
   - `sd_ftype`: a class type as a pair `(C, Ts)`, `sd` for ≺:, a lookup as
     a relation, and `Some` around the types in `st`.
   Always use a table, so that every walkthrough starts the same way, with
   one row for each encoding in the statement, usually two to six, premises
   first. An encoding that appears in both gets one row. For `vsub_trans`:

   | In the statement | Paper (or Java) | Meaning |
   |---|---|---|
   | `vsub G v T U` (premises and conclusion) | Δ ⊢ v(T, U) | T and U are related as variance `v` requires |
   | `Co`, `Contra`, `Inv`, `Bi` | +, −, o, * | the four variances `v` can be |

   Give an assumption about the class table one row, in words, without
   unfolding it: `Hct : CT_ok` is "the class table is well formed", and
   `Hsc : super_closed` is one fact that follows from it. Leave out plain
   declarations such as `G : ctx` or `T : typ` unless the type itself needs
   explaining.

   Explain any other encoding at the step
   where it first appears ("Things to keep straight" lists the common
   ones), and give the paper or Java form next to a state whenever its
   types are hard to read. Point to `docs/encoding.md` once, as the page to
   look things up in. If they know the encoding, skip all this.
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
   explains this with `value_new_cons`; point to it.
4. Set up the editor so they can see each state themselves (section 3 of
   this skill says how to use it at each step). Find out whether you can
   move their editor: `.claude/skills/walkthrough/goto.sh check` prints `yes`,
   or `no:` and the reason. Don't test for `code` yourself: it can be missing
   from your `PATH` although it works, and it can exit with 0 without moving
   anything; the script handles both. If it says yes, open the file for them
   with `.claude/skills/walkthrough/goto.sh FILE:LINE` at the statement. If
   it says no, tell them which file to open and, once, that you can't move
   their cursor, why, and that they'll click at each step themselves. Explain, briefly, as one short orientation:
   * **The goals panel.** VsRocq shows the proof state in a tab named
     **Rocq Goals** beside the editor: hypotheses above the line, the goal
     below it, the other goals listed after it, and messages (errors, output
     of `Check`) at the bottom. It opens at their first step (the first
     time they press →), not before, and you can't open it for them; **Rocq:
     Display Proof View** in the Command Palette does nothing before the
     first step either.
     In the Claude Code panel (`CLAUDE_CODE_ENTRYPOINT` is `claude-vscode`),
     the tab can open in the same pane as this conversation and hide it,
     since VsRocq opens it one pane to the right of the `.v` file. You can't
     move tabs, and VsRocq has no setting for this, so tell them, at the
     first step: if it covers this conversation, right-click the **Rocq
     Goals** tab and choose **Split & Move**, then **Move Right**, which
     gives it a pane of its own. Then click the three dots (**...**) at
     the top right of the **Rocq Goals** pane and choose **Lock Group**
     from the menu: otherwise, once they've clicked in the goals
     pane, your next cursor move opens a second copy of the `.v` file there
     (Claude Code locks its own pane, so VS Code uses the unlocked one they
     were in last). If a second copy does appear,
     they can close it, then lock the pane. Both last until the pane closes
     or the window reloads. To keep the tab from covering this
     conversation for good, keep Claude in the side bar (**Claude Code:
     Open in Side Bar**) or in the pane to the left of the `.v` file.
   * **The buttons** at the top right of the editor, while a `.v` file is
     open: ↓ **Step Forward** (check the next command), ↑ **Step Backward**,
     → **Interpret to point** (check up to the cursor). Keys: Alt+↓/↑/→ on
     Windows and Linux, Ctrl+Option+↓/↑/→ on a Mac (the keys follow the
     computer VS Code's window runs on, not the container; ask if you don't
     know which). Checked commands are highlighted.
   * **Manual or Continuous mode.** Before writing the first step's message,
     run `.claude/skills/walkthrough/proof-mode.sh status`, which prints the
     mode set in this repository's or the remote settings:
     - `continuous`: they're already in it. Don't recommend or offer it, and
       don't ask them to press →; say in a sentence that VsRocq is in
       Continuous mode, so the panel follows the cursor (if it doesn't
       open, they can click just after the step). If you can't move their
       cursor, they must still click at each step (section 3).
     - `manual`: they're in Manual mode; recommend Continuous, as below.
     - `unknown`: neither sets it, or they can't be read. Their own User
       settings, on their computer, may set it, where you can't see it. Ask
       which mode they're in (→ is greyed out in Continuous mode), give the
       → instruction for Manual only ("if → is greyed out, just look at the
       panel"), and recommend Continuous if it's Manual.

     When you recommend it, and only if you can move their cursor, say why
     **Continuous** mode suits a walkthrough: the panel follows the cursor,
     so saying "next" is all they need to do. VsRocq starts in **Manual**
     mode, where they must also press a button at each step, or the panel
     keeps showing an old state. Offer to switch it for them. It's a
     suggestion: Manual works too, and keeps the panel still when they
     click elsewhere in the file. Ask which they'd like at the end of the
     message for the first step. Only when they say yes, or ask for a mode,
     run `.claude/skills/walkthrough/proof-mode.sh continuous` (or
     `manual`, to switch back). It writes the setting to VS Code's remote
     settings, in the container and outside the repository. Tell them that
     it stays set in this container after the walkthrough, that it
     overrides their own User setting here, and that they can ask you to
     switch back (or use the Remote tab in Settings). Then bring the
     goals back: switching can empty the **Rocq Goals** tab, and VsRocq
     fills it again only when the cursor's position changes, so going to
     where the cursor already is does nothing. Wait for VS Code to notice
     the setting, then move the cursor away and back:
     `sleep 3; .claude/skills/walkthrough/goto.sh FILE:LINE:1; sleep 1; .claude/skills/walkthrough/goto.sh FILE:LINE`.
     Ask whether the panel shows the state. If it's empty, or says "Not in
     proof mode", they should click just after the step's period. Suggest
     **Developer:
     Reload Window**, then clicking there again, only if the click didn't
     help. Never ask them to press → in Continuous
     mode: VsRocq disables it (a greyed-out → means the mode is on). If the script fails (outside a container
     there are no remote settings), don't edit settings files yourself;
     tell them how: run **Preferences: Open Settings (UI)** from the
     Command Palette (don't give the shortcut as "Cmd+,": the comma reads
     as punctuation, and Cmd with + zooms in), search for `vsrocq proof
     mode`, and set **Vsrocq › Proof: Mode**. After `unknown`, assume
     Manual until they answer, you switch it, or they say the goals changed
     without pressing anything. Once you know the mode, give only that mode's instructions (section
     3), and don't recommend switching again unless they say that pressing
     a button each time is a nuisance.
   * **Clickable locations.** Run `printenv CLAUDE_CODE_ENTRYPOINT` once. If
     it prints `claude-vscode`, you run in the Claude Code panel, where only
     Markdown links are clickable: write every location as
     `[FILE:LINE](FILE#LLINE)`, such as
     `[theories/Inversion.v:114](theories/Inversion.v#L114)`. Otherwise you run in a
     terminal: write it as plain `FILE:LINE`, with nothing glued to it, such
     as `theories/Inversion.v:114`, which VS Code's terminal turns into a link.
     Either way, FILE is relative to the repository's root. Tell them once
     that clicking a location (Ctrl+click, or Cmd+click on a Mac, in the
     terminal) opens the file there, which is how they get back to a step,
     or follow along if you can't move their cursor. If you can, tell them too
     that you'll move it as you go, and stop if they ask.

   * **Asking and getting around.** Say once, in one short table or list,
     that they can say these at any step (plain words; anything close
     works). Make questions the first row, with examples from this proof: a
     name, a symbol or tactic, and "why this step?" (for `vsub_trans`:
     "what is `ST_Tran`?", "what does `eapply` do?", "why this step?").
     Say that they get a definition, an explanation or a link to the Rocq
     manual, then carry on from the same step. Then the rest: "next"; "back"; "next case"; "skip to ..." (a line, a tactic or a
     case, such as "skip to the Inv case"); "summarize the rest"; "stop".
     "Answering questions" and "Moving around" in section 3 say what to do
     for each.
   * **Restarts.** Say once that a restart of VS Code or the devcontainer
     loses nothing: the proof state comes back when they press → again (or, in
     Continuous mode, click in the proof), and
     each step ends with a resume line they can paste into a new
     conversation (`/clear` first, or a new one, keeps it small). If, after
     files were rebuilt, Rocq reports a lemma that exists as "not found",
     the editor's Rocq server has old compiled files loaded: run
     **Developer: Reload Window** from the Command Palette.

   `docs/stepping-through-proofs.md` has the details and pictures; point to
   it rather than repeating it.

   Then, at the first step, make sure they can see the state before you
   explain anything: move their cursor to just after it (section 3), ask
   them to press → (in Continuous mode, just to look; → is disabled there)
   in a bold line of its own, as in section 3, quote the state they should
   see, ask whether they see it, offer Continuous mode unless they're
   already in it, and end your message there: don't explain the step yet.
   Explain it in your next reply, once they confirm that the **Rocq Goals**
   tab appeared and shows that state. If it didn't, help them first (focus
   in the `.v` file, then → in Manual mode; the troubleshooting list in the guide) rather
   than going on.

### The Box example

`examples/box/BoxOk.v` and `BoxRun.v` compile only in a copy of `theories/`
whose class table is the one in `examples/box/table.v.in`; opened where they
are, they show errors such as "Unable to locate library". So:

1. Run `make example-edit` first (under a minute). It builds that copy in
   `examples/box/build`, where the two files are links to the originals.
   It needs `rocq`; without it, run the same command in the
   `rocq/rocq-prover:9.2` image, as in step 1 of `QUICKSTART.md`.
2. Use the path in the copy for everything: `scripts/proof-states.sh`,
   `goto.sh`, locations and resume lines, for example
   `examples/box/build/theories/BoxRun.v`. If the learner has the original
   open, tell them to close it, and why.
3. Open with the point, before any Rocq, and keep coming back to it. Show
   the program in Java (`Cell`, `Box`, `open` and the call, from
   `table.v.in` and the top of `BoxRun.v`) and say: VarJ accepts this call
   and Java doesn't; we'll see why it's allowed, and why it's still safe.
   Then ask the learner why the parameter type isn't simply
   `Box<Cell<Animal>>`. (`Cell` is invariant, since `set` takes an `X`, so
   `Cell<Dog>` isn't a subtype of `Cell<Animal>`, and `Box`'s covariance
   has nothing to carry over. The file explains this in a comment and
   doesn't prove it.)
4. For the first state (section 2, item 2), show the two types side by side
   (`docs/encoding.md` and the top of `BoxRun.v` have them):

   | Java | Paper | Rocq | Name |
   |---|---|---|---|
   | `Cell<Dog>` | `∃∅.Cell<Dog>` | `TEx [] Cell [dogT]` | `cell_dogT` |
   | `Cell<? extends Animal>` | `∃X→[⊥-Animal].Cell<X>` | `TEx extends_animal Cell [TVar 0]` | `cell_wildT` |

   Explain `TEx`, `TVar 0`, and bounds as options, then read `cell_sub`'s
   goal, `st G (Some cell_dogT) (Some cell_wildT)`, in words. Explain `sd`
   (≺:), `se` (⊏:), `pack` and `bsubst` when they first appear.
5. Go through four parts, in this order. Begin each with its question, and
   end it with the answer in a sentence:

   | Question | Lemma | Answer |
   |---|---|---|
   | What does the wildcard do? | `cell_sub` | Use-site variance: `Cell<Dog>` <: `Cell<? extends Animal>`; SE-Pack hides `Dog`, after checking that it's within the bounds |
   | What does `+` do? | `box_sd` | Definition-site variance carries that over to `Box<...>`; Java rejects this step |
   | Why does `open` return an `Animal`? | `open_body_typing` | Capture: opening the cell's type gives an unknown `X` below `Animal` |
   | Is it safe? | `call_runs` | The program runs to `new Dog()`, which is an `Animal` |

   In `open_body_typing`, summarize the proof of `Hget` (an ordinary call)
   and go to the second `apply T_Subs`, where the capture is, and
   `captured_animal`. In `call_runs`, show the expression after each step
   in Java, and don't go into the `{ ... }` proofs unless asked.
6. Skip the bookkeeping: the lemmas named `ok_...`, `fields_...`,
   `typing_new...`, `..._value` and `step_...`, and all of `BoxOk.v` but
   its end. Bullets that only rule out list positions (`intros [|[|i]]`)
   need one sentence, once.
7. Finish by saying what the example is evidence of: this call combines
   both kinds of variance with capture, and `call_sound` (at the end of
   `BoxOk.v`) applies the general theorem to it: the call's type alone
   guarantees that it never gets stuck. Offer `sd_ftype` next, for why
   variance is safe in general, or `/walkthrough soundness`. Offer
   `call_typing` only if they ask how the parts fit together.

## 3. Each step

For each step, usually one tactic line (group trivial ones, such as a run of
`subst` or `simpl`, into one step):

* show the line and the state **before** and **after** (the previous
  header's state is the "before"), or just what changed if the state is long;
* tell them how to see that state in the editor. If you can, move their
  cursor to just after the step's last period, with
  `.claude/skills/walkthrough/goto.sh FILE:LINE`, where LINE is the header's
  line (the last line of the command). It works out the column, so
  **Interpret to point** checks exactly through this step (it checks up
  to the last command before the cursor). Do this at every step, before you
  write the message, and never say you moved the cursor unless the script
  succeeded. If it fails, or they say the cursor didn't move, run
  `goto.sh check`, tell them what it says, and have them click instead.
  Then say what to press, on a
  line of its own and in bold, so it doesn't get lost in the explanation,
  near the top of the step (right after the tactic line, before the states),
  so they can press it and watch the panel while they read:
  "**Press → (Interpret to point) at the top right of the editor** (or
  Alt+→)", with the key for their computer. In Continuous mode, skip this:
  the panel follows the cursor, so the jump alone shows the state (if they
  moved the cursor themselves, it shows the state there). If they're following along
  one step at a time, ↓ **Step Forward** does the same. If you can't move
  their cursor, ask them, at every step and in both modes, to click: in a
  bold line of its own, "**Click just after the period on line N**" (Ctrl+G
  goes to a line), with → after it in Manual mode. Don't tell them then that
  "next" is all they need to say. Point at what to look at in the panel: the new
  hypothesis, the changed goal, the goal count. Don't move their cursor
  while they may be typing or after they've asked you not to;
* say what the tactic does in general, in a sentence, then what it did here:
  which hypotheses it added, removed or rewrote, how many goals it made or
  closed, and where new names came from. The first time a tactic comes up in
  the session, link its name to its entry in the Rocq manual ("Tactic
  links" below); don't link it again, and don't let the link replace the
  explanation;
* say why the step is there: what would go wrong without it (for example why
  `remember (EField e f) as e0` comes before `induction H`), and for a
  proof case, which typing, subtyping or reduction rule it handles;
* then stop. Let them say "next", ask a question, or ask to go faster or
  slower. Now and then, ask them to predict the next state or which tactic
  would close a goal before you show it;
* end the message with a resume line, on a line of its own, naming the
  **next** step's location: `` Resume later: `/walkthrough LEMMA from FILE:LINE` ``
  (for example `` `/walkthrough sd_ftype from theories/LookupFacts.v:434` ``).
  If VS Code restarts, that line is the last thing in the transcript, ready
  to paste into a new conversation. Write it as code, not as a link. When
  the proof is done, leave it out.

Adapt to them: explain Rocq notation (`====` separates hypotheses from the
goal; `;` runs a tactic on every goal the previous one made; `try`, `eauto`,
`\in`, `%var`) the first time it appears, and skip what they already know.

At the first dense step (such as `eapply ST_Tran` in `vsub_trans`, where
`?B2` first appears), remind them once that they can ask, naming what looks
odd there: "If `?B2` looks strange, ask." Don't repeat it at later steps.

### Answering questions

They can ask about anything in the proof: a tactic, a name, a symbol, a
hypothesis, or why a step is needed.

* **A name from this repository** (a lemma, rule, definition or
  constructor): find it in `theories/`, quote its real definition or
  statement, trimmed to what matters, with its location, then explain it in
  words and say how this step uses it. For one of the papers' notions, give
  the paper's notation too.
* **A name from Rocq's standard library**: get its statement from Rocq
  (`Check` or `Print` in a scratch file outside the repository, compiled
  with `rocq compile -Q theories VarJ`), not from memory.
* **A tactic**: say what it does in general and what it did here, and link
  its manual entry ("Tactic links" below), even if you linked it before.
* **A symbol or a hypothesis**: say what it means, or which step introduced
  it.

The first time they ask about a name, add how to look one up themselves in
VsRocq: click the name in the `.v` file, right-click it, and choose
**Check** (its type, which for a lemma is its statement) or **Print** (its
definition). It works for names that Rocq has loaded, not for hypotheses.

End an answer by saying which step they're on and that "next" goes on from
there, with the same resume line as before. Don't advance the proof or move
their cursor off the step; if you opened another file to show a definition,
move it back.

### Tactic links

The entry for a tactic in the Rocq 9.2 reference manual is at
`https://rocq-prover.org/doc/V9.2.0/refman/PAGE#rocq:tacn.TACTIC`, with PAGE
from this table:

| PAGE | Tactics |
|---|---|
| `proof-engine/tactics.html` | `apply`, `eapply`, `exact`, `assumption`, `intros`, `revert`, `assert`, `pose`, `pose-proof` (for `pose proof`), `specialize`, `remember`, `set`, `exfalso`, `contradiction` |
| `proofs/writing-proofs/reasoning-inductives.html` | `destruct`, `induction`, `inversion`, `injection`, `discriminate`, `constructor`, `econstructor`, `split`, `left`, `right`, `exists`, `eexists` |
| `proofs/writing-proofs/equality.html` | `rewrite`, `subst`, `reflexivity`, `symmetry`, `f_equal`, `replace`, `change`, `unfold`, `fold`, `simpl`, `cbn`, `cbv` |
| `proofs/automatic-tactics/auto.html` | `auto`, `eauto` |
| `proofs/automatic-tactics/logic.html` | `congruence` |
| `addendum/micromega.html` | `lia` |
| `proof-engine/ltac.html` | `try`, `repeat` |

For example,
[`apply`](https://rocq-prover.org/doc/V9.2.0/refman/proof-engine/tactics.html#rocq:tacn.apply).
For anything not in the table, link the
[tactic index](https://rocq-prover.org/doc/V9.2.0/refman/rocq-tacindex.html)
instead of guessing an address. In the Claude Code panel, write a Markdown
link; in a terminal, give the plain address after the tactic's name. On a
line with several new tactics, link only the one or two that matter to the
step. The manual is a reference, dense for a beginner: offer it for looking
up a tactic's general rule and variants, not as something to read first.

To learn Rocq from the start, the book to read is
[*Logical Foundations*](https://softwarefoundations.cis.upenn.edu/lf-current/index.html),
the first volume of *Software Foundations*, which is free and has exercises.
Mention it once if the learner says they're new to Rocq or struggles with
the basics, and in the closing message ("Finishing"). Don't link it at each
tactic: its chapters build on each other, and `lf-current` follows the
latest edition, so link only its index page.

### Moving around

Take these in whatever words the learner uses:

* **"back"**: return to the previous step: move their cursor there and show
  that state again.
* **"next case"**, **"skip to ..."**: go to the first step of the next case
  (the next bullet at the current level, or the level above when this one
  has none left), or to the place they named. Say in a sentence or two what
  the skipped steps did, from the states, then continue as usual. If the
  place is ambiguous, pick the nearest match after the current step and say
  which.
* **"summarize the rest"** (or "skip to the end"): explain the remaining
  steps in a few lines, by case, move their cursor to just after the
  proof's last tactic, and finish as below.
* **"stop"**, or a message that shows they're done ("thanks, I get it"):
  finish as below, without going through the remaining steps.

At the first step of a case that repeats an earlier one's argument, remind
them in one line that they can say "next case" or "summarize the rest".

### Finishing

When a proof is done, or they stop early, end with a short closing message:

* what the proof showed, in a few lines; if they stopped early, also the
  resume line for the step they'd reached;
* if you switched them to Continuous mode, that it's still on in this
  container, and that they can say "switch back to Manual" (do that before
  `/clear`, or ask for it in any later conversation). Don't switch it
  unasked;
* that there's nothing to save or close, and that `/clear` before the next
  proof or an unrelated task saves tokens, since this conversation is
  otherwise sent again with every message, and a new walkthrough doesn't
  need it;
* one line saying where to look tactics up: the Rocq manual's
  [tactic index](https://rocq-prover.org/doc/V9.2.0/refman/rocq-tacindex.html);
  and, for learning Rocq from the start, with exercises,
  [*Logical Foundations*](https://softwarefoundations.cis.upenn.edu/lf-current/index.html)
  (in a terminal, give the plain addresses). Leave out *Logical
  Foundations* if they already know Rocq;
* one or two suggestions for what's next, each as a command to paste after
  `/clear`, such as `/walkthrough inv_field`.

For what's next, offer the next proof on the
route, the guide's broken-proof experiment (delete the last two tactic lines
of `value_new_cons`, on a copy), or proving a small lemma of their own
(see "Add a lemma" in `QUICKSTART.md`).

## 4. Resuming

The learner may come back after a restart of VS Code or the devcontainer,
in this conversation ("I'm back") or in a new one with a resume line such
as `/walkthrough sd_ftype from theories/LookupFacts.v:434`. Rocq's state
isn't saved, but the file determines it, so nothing needs restoring:

1. Run `scripts/proof-states.sh` for the lemma again (the file may have
   changed since; never reuse old states or line numbers). If the location
   no longer matches a step (a line moved), find the step by its tactic and
   say so.
2. Recap the steps before it in two or three lines, from those states (what
   the goals are and what's been established), not from memory of an
   earlier conversation. Skip what the learner says they already know, and
   ask briefly what they know if a new conversation doesn't say.
3. Set up the editor as in section 2 step 4, but briefly: run
   `printenv CLAUDE_CODE_ENTRYPOINT`,
   `.claude/skills/walkthrough/goto.sh check` and
   `.claude/skills/walkthrough/proof-mode.sh status` again (a restart can
   change them), move their cursor to just before the step to resume,
   that is, just after the previous step, ask them to press → in a bold line
   of its own (in Continuous mode, just to look), quote the state they should see, and end the message there.
   In a new conversation, if the status is `unknown`, also ask, in a
   sentence, which mode they're using (→ is greyed out in Continuous mode).
   Offer Continuous only if it's Manual.
4. Once they confirm, continue with that step as in section 3.

## Things to keep straight

* Your replies are shown in a terminal or in the Claude Code panel, which
  render Markdown but not HTML. Write keys as plain text (Ctrl+Shift+Enter,
  Cmd+click), never with `<kbd>` or any other HTML tag, and quote code with
  backticks.
* Type variables are de Bruijn indices. An existential type `TEx D C Ts`
  binds the whole group `D` at once, and a context is a list of groups,
  innermost first; `CLAUDE.md` and "Find your way around" in
  `QUICKSTART.md` explain it. `ren` and `subst` rename and substitute in
  parallel, and `up n σ` lifts a substitution under a group of `n`
  variables.
* The only axiom is the class table `CT`; lemmas assume `CT_ok` (it is
  well formed) or facts derived from it, as section hypotheses that become
  their first arguments. `Print Assumptions` lists what a result depends on.
* `docs/rules.md` lists where the encoding deviates from the paper's rules,
  by number, and `docs/references.md` the gaps found in the paper proofs;
  cite them rather than the paper when a rule looks different.
* The papers use different names for the same things. TameFJ's subclassing
  ⊏⊏: (SC-*) is the dissertation's ≺: (SD-*, with variance), its extended
  subclassing ⊏: (XS-*, XS-Env) is the dissertation's existential
  subtyping ⊏: (SE-*, SE-Pack), and its F-* well-formedness rules are the
  dissertation's W-* (TameFJ's F-Env is for Δ, VarJ's W-Env for Γ). The
  notation table in `docs/references.md` has them all; use it when a
  learner reads a proof in either paper.
* When one of these first appears in a proof state, explain how it encodes
  the paper's notation (`docs/encoding.md` has the wording for beginners,
  and the notes under the notation table the details):
  - the variances +, −, *, o are `Co`, `Contra`, `Bi`, `Inv`;
  - a bound is an `option typ`: `None` is ⊥, and a type T used as a bound
    is `Some T`, which is why `st` and `se` relate `Some _`;
  - under an existential's group `D` the same variable is index
    `x + length D`, and `ren (shift (size Ds)) T` moves a type into the
    scope of an output context `Ds`;
  - the paper's over-bar sequences are lists, matched by position (the
    "Sequences: the over-bar notation" table in `docs/references.md`): a
    premise over a list, such as Δ ⊢ T̄ ok, is
    `forall i T, nth_error Ts i = Some T -> ...`, and list lengths are
    separate premises; [T̄/X̄] is `inst Ts` or `cons_n Ts σ`, an operation
    on each element is `map`, pairs (R̄, Ū) are `combine`, and a range
    X̄→[B̄_L-B̄_U] is a list of bound pairs with no names, since a variable
    is its position;
  - expression variables are positions in Γ, with `this` last in a method
    body;
  - lookups (`fields`, `ftype`, `mtype`, `mbody`) are relations, so
    "undefined" means there is no derivation.
* **Name and link each source.** The first time a message in the session
  mentions the dissertation or a paper, give its author and title, with the
  title as the link; don't write only "the dissertation" or "the paper".
  After that, the short name is enough. Mention only the sources the proof
  needs.

  | Short name | First mention |
  |---|---|
  | the dissertation | John Altidor's dissertation, [*Subtyping with Generics: A Unified Approach*](https://jgaltidor.github.io/dissertation.pdf), which proves VarJ sound by hand |
  | the VarJ paper | Altidor, Reichenbach and Smaragdakis, [*Java Wildcards Meet Definition-Site Variance*](https://doi.org/10.1007/978-3-642-31057-7_23), ECOOP 2012 |
  | TameFJ | Cameron, Drossopoulou and Ernst, [*A Model for Java with Wildcards*](https://ncameron.org/papers/cameron_ecoop08_full.pdf), ECOOP 2008 (the full version, with proofs) |
  | FJ | Igarashi, Pierce and Wadler, [*Featherweight Java*](https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf), TOPLAS 2001 |

  When you cite a lemma whose page `docs/references.md` gives, link that
  page by adding `#page=N` to the PDF's address, where N is the PDF's page:
  the printed page for TameFJ and FJ, and the printed page plus 15 for the
  dissertation (Lemma 32 of TameFJ, p. 61, is
  `https://ncameron.org/papers/cameron_ecoop08_full.pdf#page=61`). Give the
  printed page in the text. In a terminal, write the plain address after
  the title.
* The papers aren't in this repository: VarJ (Altidor, Reichenbach and
  Smaragdakis, ECOOP 2012), whose rules and proofs are in the author's
  dissertation, TameFJ (Cameron, Drossopoulou and Ernst, ECOOP 2008) and
  FJ. `scripts/fetch-references.sh` downloads the dissertation, TameFJ's
  full version and FJ into the gitignored `references/`. Don't quote their
  rules or lemmas from memory;
  the comments, `docs/rules.md` and `docs/references.md` are the source
  here.
