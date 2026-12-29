# Example class tables

The soundness theorems assume a class table `CT` that `CT_ok` says is well formed. `CT` is an axiom (`Parameter CT` in `theories/ClassTable.v`), so the theorems hold for every well-formed table, but nothing in `theories/` shows that a table with real classes can be well formed. If none could, the theorems would hold only for the table with no classes. The examples here show that one can.

`make example` runs [`scripts/check_example.sh`](../scripts/check_example.sh), which builds a temporary copy of `theories/` in which `Parameter CT` is replaced by the definition in [`box/table.v.in`](box/table.v.in), and adds [`box/BoxOk.v`](box/BoxOk.v) and [`box/BoxRun.v`](box/BoxRun.v). The proofs in `theories/` can't look inside the opaque `CT`, so they compile unchanged for the concrete table. `BoxOk.v` proves `CT_ok` for it and applies the soundness theorems, and `BoxRun.v` types and runs a program. Both print the assumptions of their results, and the script fails unless each is closed, with no axioms left. CI runs it too.

## The Box example

The example is a call that VarJ accepts and Java rejects, although it's safe:

```java
class Animal extends Object { }
class Dog extends Animal { }

// Covariant: a Box only hands out Xs.
class Box<+X extends Object> extends Object {
  X item;
  X get() { return this.item; }
}

// Invariant: a Cell hands out Xs and takes them in.
class Cell<X extends Object> extends Object {
  X val;
  X get() { return this.val; }
  Cell<X> set(X v) { return new Cell<X>(v); }
}

class Client extends Object {
  Animal open(Box<Cell<? extends Animal>> b) { return b.get().get(); }
}

new Client().open(new Box<Cell<Dog>>(new Cell<Dog>(new Dog())))
```

The parameter type can't be `Box<Cell<Animal>>`: `Cell` is invariant, so `Cell<Dog>` isn't a subtype of `Cell<Animal>`. With the wildcard, the call needs everything VarJ combines. [`box/BoxRun.v`](box/BoxRun.v) proves each part:

| | Lemma | Why |
|---|---|---|
| `Cell<Dog>` <: `Cell<? extends Animal>` | `cell_sub` | Use-site variance: the wildcard hides `Dog` |
| `Box<Cell<Dog>>` <: `Box<Cell<? extends Animal>>` | `box_sd`, `box_sub` | Definition-site variance: `Box` is covariant. Java rejects this step. |
| `b.get().get()` has type `Animal` | `open_body_typing` | Wildcard capture: the cell holds an unknown `X`, and `X` <: `Animal` |
| The call has type `Animal` and runs to `new Dog()` | `call_typing`, `call_runs` | It's safe: a `Dog` is an `Animal` |

[`box/BoxOk.v`](box/BoxOk.v) proves that the class table is well formed, and applies the soundness theorems to it and to this call (`call_sound`).

## Stepping through the example

These files only compile in such a copy, so an editor that opens them where they are reports errors, such as "Unable to locate library BoxOk with prefix VarJ". To step through them, run

```sh
make example-edit
```

and open `examples/box/build/theories/BoxRun.v` (or `BoxOk.v`) instead. It builds the copy in `examples/box/build/`, which git ignores, and keeps it. The two files there are links, so editing them edits the originals; the other files are copies. Run it again after changing `theories/` or the class table. `make clean` removes the copy. With Claude Code, `/walkthrough the Box program` does this for you.

## Adding an example

To add an example, make a folder with a `table.v.in` that defines `CT` (and anything it uses) and `.v` files whose `Print Assumptions` should all be closed, and run `scripts/check_example.sh FOLDER`.
