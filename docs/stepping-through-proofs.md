# Stepping through the proofs

You'll learn the most from these files by running each proof one tactic at a
time and watching the goal change, as you would in CoqIDE or Proof General.
There are two ways to do that:

* [In VS Code, in the devcontainer](#in-vs-code-in-the-devcontainer). Nothing
  to install except Docker, VS Code and its Dev Containers extension.
* [Outside the devcontainer](#outside-the-devcontainer). Install Rocq on your
  machine, then use VS Code, CoqIDE or Proof General.

Either way, [try it on a broken proof](#try-it-on-a-broken-proof) at the end.

To have Claude Code explain each step as you go, type `/walkthrough` in
Claude (see [Let Claude walk you through a proof](../QUICKSTART.md#walkthrough)
in the quick start). In VS Code, Claude moves your cursor to each step it
explains, so you only have to press **Interpret to point**, or nothing at all
in [Continuous mode](#manual-and-continuous-modes).
`scripts/proof-states.sh theories/Inversion.v inv_field` prints the same
states as the goals panel, for a whole proof at once, in a terminal.

## How a tactic proof works

A tactic proof works **backward**, from what you want to prove toward what
you can assume; this is also called goal-directed reasoning. The proof state
has two parts:

* the **goal**, below the `====` line: what is left to prove;
* the **hypotheses**, above it: what you may assume, because the statement
  assumes it (for `inv_field`, that `EField e f` has type `T`) or
  because an earlier step established it.

[Reading the encoding](encoding.md) explains how types such as
`Cell<? extends Animal>` look in these states.

Each tactic either proves the goal outright or replaces it with goals that
are easier to prove, and the proof is complete when no goals are left.
`apply` shows this most clearly. Here is the proof of
`value_new_cons` in [`theories/Syntax.v`](../theories/Syntax.v), whose
comments give the goal at each point:

```
Lemma value_new_cons
  (* If *)
  (C : cname) (Ts : list typ) (v : exp) (vs : list exp)
  (Hv : value v)
  (Hvs : value (ENew C Ts vs))
  :
  (* Then *)
  value (ENew C Ts (v :: vs)).
Proof.
  (* Goal: value (ENew C Ts (v :: vs)) *)
  apply V_New.
  (* [apply V_New] matched the conclusion of rule [V_New] against the goal
     and left its premise as the goal:
       forall (i : nat) (v0 : exp), nth_error (v :: vs) i = Some v0 -> value v0 *)
  intros i v' Hi.
  (* Take any i and v' (the v0 above), with
     Hi : nth_error (v :: vs) i = Some v'.  Goal: value v' *)
  destruct i as [|i].
  - (* Case i = 0: Hi says the head v is v'. *)
    cbn in Hi.            (* Hi : Some v = Some v' *)
    injection Hi as Hi.   (* Hi : v = v' *)
    rewrite <- Hi.        (* Goal: value v *)
    exact Hv.             (* which is Hv: this goal is done *)
  - (* Case i = S i: Hi says v' is element i of the tail vs. *)
    cbn in Hi.            (* Hi : nth_error vs i = Some v' *)
    inversion Hvs as [C' Ts' vs' Hall].
    (* Hvs could only come from rule V_New, so its premise holds:
         Hall : forall (i : nat) (v : exp), nth_error vs i = Some v -> value v
       inversion also adds the equations it used, H : C' = C,
       H0 : Ts' = Ts and H1 : vs' = vs. *)
    subst.                (* subst uses up those equations *)
    apply (Hall i).       (* Hall reduces the goal to: nth_error vs i = Some v' *)
    exact Hi.             (* which is Hi; no goals are left *)
Qed.
```

`apply V_New` matches the conclusion of the rule `V_New` (an object
creation is a value if each of its arguments is) against the goal and
replaces the goal with the rule's premise: that each argument of
`ENew C Ts (v :: vs)` is a value. `exact Hv` proves a goal outright,
because the goal is exactly the hypothesis `Hv`. Together, the `apply`s
build a derivation of `value` from the bottom up: from its conclusion
toward what is already known at its leaves. The `-` bullets mark the two
cases that `destruct i` made; each must be finished before the next
starts.

Other tactics fit the same picture: `intros` turns an assumption in the goal
(`A -> B`, or `forall x, ...`) into a hypothesis and leaves `B` to prove;
`destruct`, `induction` and `inversion` split the goal into one goal per
case, each with the hypotheses of its case.

To look up any tactic, use the Rocq manual's
[tactic index](https://rocq-prover.org/doc/V9.2.0/refman/rocq-tacindex.html).
The manual is a precise but dense reference; to learn the tactics from
scratch, with exercises, read
[*Logical Foundations*](https://softwarefoundations.cis.upenn.edu/lf-current/index.html),
the first volume of the free online series *Software Foundations*.

## In VS Code, in the devcontainer

The devcontainer installs the [VsRocq](https://github.com/rocq-prover/vsrocq)
extension, and its image includes VsRocq's language server
(`vsrocq-language-server`), so stepping works with no setup.

1. Open the repository in VS Code and choose **Reopen in Container** (see
   step 1 of the [quick start](../QUICKSTART.md)). The first time, wait for
   `make` to finish in the terminal.
2. Open a file, say [`theories/Inversion.v`](../theories/Inversion.v).
3. Step through the file with the buttons, keys or commands below. The first
   step opens the **goals panel**, a tab named **Rocq Goals** beside the
   editor; until then there is none. The commands checked so far are
   highlighted in the editor. The goals panel shows the hypotheses and the
   goal(s) after the last command checked, and any messages, such as the
   output of `Check` or an error.

### Buttons, keys and commands

When a `.v` file is open, VsRocq adds these buttons to the editor's title bar
(top right, next to VS Code's own **Split Editor** button):

| Button | Command | Linux / Windows | macOS | What it does |
| :---: | --- | --- | --- | --- |
| <img src="images/codicons/arrow-down.svg" width="20" alt="down arrow"> | **Rocq: Step Forward** | <kbd>Alt</kbd>+<kbd>↓</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>↓</kbd> | Check the next command (one tactic, or one `Lemma`, `Proof.` or `Qed.`) |
| <img src="images/codicons/arrow-up.svg" width="20" alt="up arrow"> | **Rocq: Step Backward** | <kbd>Alt</kbd>+<kbd>↑</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>↑</kbd> | Undo the last command checked |
| <img src="images/codicons/arrow-right.svg" width="20" alt="right arrow"> | **Rocq: Interpret to point** | <kbd>Alt</kbd>+<kbd>→</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>→</kbd> | Check (or undo) up to the cursor: CoqIDE's "go to cursor" |
| <img src="images/codicons/fold-down.svg" width="20" alt="arrow to a line below"> | **Rocq: Interpret to end** | <kbd>Alt</kbd>+<kbd>End</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>End</kbd> | Check the whole file |
| <img src="images/codicons/fold-up.svg" width="20" alt="arrow to a line above"> | **Rocq: Reset** | | | Undo everything: back to the top of the file |
| <img src="images/codicons/stop-circle.svg" width="20" alt="stop sign in a circle"> | **Rocq: Interrupt** | | | Stop a command that's taking too long |

The commands are also in the Command Palette
(<kbd>Ctrl</kbd>/<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>P</kbd>, then type
"Rocq"), and **Interpret to point** is in the editor's right-click menu. The
keys apply only when the cursor is in a Rocq file. The quickest way to look
at one step of a proof is to click just after a tactic and press **Interpret
to point**.

These are VsRocq's default keys and buttons (as of VsRocq 2.6.1). To change a
key, search for "Rocq" in **Keyboard Shortcuts**; to hide the buttons, turn
off the setting **Vsrocq › Proof: Display-buttons**. (The icons above come
from VS Code's Codicons; see [their licence](images/codicons/README.md).)

This animation, from VsRocq's own README, shows stepping in a different
Rocq file: the toolbar buttons at the top right, the highlighted commands, and
the goals panel on the right.

![VsRocq stepping through a proof in Manual mode](https://raw.githubusercontent.com/rocq-prover/vsrocq/v2.6.1/gif/manual-mode.gif)

### Manual and Continuous modes

By default, VsRocq runs in **Manual** mode, which works like CoqIDE and Proof
General: Rocq checks only as far as you step. In **Continuous** mode, it
checks the whole file as you type, and the goals panel follows your cursor:
click anywhere in a proof to see the goal at that point, with no stepping. To
switch, change the setting **Vsrocq › Proof: Mode** (`vsrocq.proof.mode`: `0`
is Manual, `1` is Continuous) in VS Code's Settings: run **Preferences: Open
Settings (UI)** from the Command Palette and search for `vsrocq proof mode`.
In the devcontainer, `.claude/skills/walkthrough/proof-mode.sh continuous` (or
`manual`) does it from the terminal, for that container only; it overrides
your User setting there. In Continuous mode, → (**Interpret to point**) is
disabled, since the panel needs no button. VsRocq's README has
[an animation of Continuous mode](https://raw.githubusercontent.com/rocq-prover/vsrocq/v2.6.1/gif/continuous-mode.gif).

### If it doesn't work

* **"Cannot find a physical path bound to logical path VarJ..."** (or
  similar): the files this one imports aren't compiled yet. Run `make` in
  VS Code's terminal (<kbd>Ctrl</kbd>+<kbd>&#96;</kbd>). VsRocq checks the
  open file itself but loads the compiled `.vo` files of the files it
  imports, so after editing, say, `theories/Typing.v`, run `make` before
  stepping through `theories/Inversion.v`.
* **"Compiled library ... makes inconsistent assumptions"**: the `.vo` files
  were compiled by a different Rocq build, such as the plain
  `rocq/rocq-prover:9.2` image (the `docker run ... make` command in the
  README) or a Rocq outside the container. Installing VsRocq's server
  rebuilds Rocq in the devcontainer, so the two can't load each other's
  files. Run `make` in the container's terminal: it notices and rebuilds
  them. (The container runs it each time VS Code connects, so this happens
  only after a build elsewhere while the window was open.)
* **No goals panel**: it opens at the first step, so click in the `.v` file
  and press → (or ↓) first. (**Rocq: Display Proof View** in the Command
  Palette does nothing before the first step.) If VsRocq says it can't
  start, run **Rocq: Troubleshooting: Show Log Output**.
* **The goals panel covers another tab**, such as Claude Code's: VsRocq opens
  it one pane to the right of the `.v` file, together with whatever is there,
  and has no setting for this. Right-click the **Rocq Goals** tab and choose
  **Split & Move**, then **Move Right**, to give it a pane of its own; it
  stays there until you close it or reload the window. To avoid it for good,
  keep Claude Code in the side bar (**Claude Code: Open in Side Bar** in the
  Command Palette) or in the pane to the left of the `.v` file.
* **A second copy of the `.v` file opens in the goals panel's pane** during a
  `/walkthrough`, after you've clicked in that pane: close the copy, click
  the three dots (**...**) at the top right of the **Rocq Goals** pane and
  choose **Lock Group** from the menu. Files then open in
  another pane, until you close this one or reload the window.
* **The goals disappear, or the panel says "Not in proof mode"**, although the
  cursor is inside a proof, for example just after switching to Continuous
  mode: click in the `.v` file, just after a tactic, and give Rocq a few
  seconds to check the file. If that doesn't help, run **Developer: Reload
  Window** from the Command Palette, then click there again.

## Outside the devcontainer

You can install Rocq on your machine to step through the proofs with an
editor you run locally. The files target Rocq 9.2 or later (see step 1 of
the [quick start](../QUICKSTART.md) for ways to install it); with
[opam](https://opam.ocaml.org/doc/Install.html), OCaml's package manager:

```sh
opam install rocq-prover
eval $(opam env)
make        # compile every file, as the devcontainer does
```

`.vo` files compiled by one Rocq build can't be loaded by another, and the
devcontainer works on this same folder. `make` keeps track of which Rocq
compiled them, and rebuilds everything when you switch between your own
Rocq and the container's, so run `make` before stepping through a proof.

Then pick an editor:

* **VS Code.** Install the language server with
  `opam install vsrocq-language-server`, and the
  [VsRocq extension](https://marketplace.visualstudio.com/items?itemName=rocq-prover.vsrocq).
  Everything in [the section above](#in-vs-code-in-the-devcontainer) then
  applies. VsRocq looks for the server, `vsrocqtop`, on your `PATH`: start
  VS Code from a shell where you've run `eval $(opam env)` (with `code .`), or
  set the extension's **Vsrocq: Path** setting to the output of
  `which vsrocqtop`. (On macOS, VS Code started from the Dock or Finder
  doesn't see the `PATH` your shell sets.)
* **CoqIDE** (now RocqIDE). Install it with `opam install rocqide` and run
  `rocqide theories/Inversion.v` from the repository's root, so that it reads
  `_CoqProject`. Its toolbar has the same buttons (forward, backward, go to
  cursor, go to end, ...), and the **Navigation** menu lists their keys.
* **Proof General** in Emacs. Install it from
  [MELPA](https://proofgeneral.github.io/#quick-installation-guide), with
  Emacs started from a shell where you've run `eval $(opam env)`. Open a `.v`
  file and step with <kbd>C-c C-n</kbd> (next), <kbd>C-c C-u</kbd> (undo) and
  <kbd>C-c C-RET</kbd> (go to the cursor). It reads `_CoqProject` too.

## Try it on a broken proof

Breaking a proof on purpose shows how Rocq reports what's missing. In
[`theories/Syntax.v`](../theories/Syntax.v), delete the last two tactic
lines of `value_new_cons` (`apply (Hall i).` and `exact Hi.`, just before
its `Qed.`). Running `make` then fails:

```
File "./theories/Syntax.v", line 434, characters 0-4:
Error:  (in proof value_new_cons): Attempt to save an incomplete proof
(there are remaining open goals).
```

Stepping shows what's missing:

1. Put the cursor on the `Qed.` line and press **Interpret to point**. Rocq
   checks up to the end of the last tactic.
2. The goals panel shows one remaining goal, `value v'`, with
   `Hi : nth_error vs i = Some v'` and `Hall` among the hypotheses. Restore
   the two lines, step backward and forward over them, and watch the goal
   disappear.
3. If you didn't put the lines back by hand, run
   `git checkout theories/Syntax.v` to restore the file.
