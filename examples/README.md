# Example class tables

The soundness theorems assume a class table `CT` that `CT_ok` says is well formed. `CT` is an axiom (`Parameter CT` in `theories/ClassTable.v`), so the theorems hold for every well-formed table, but nothing in `theories/` shows that a table with real classes can be well formed. If none could, the theorems would hold only for the table with no classes. The examples here show that one can.

`make example` runs [`scripts/check_example.sh`](../scripts/check_example.sh), which builds a temporary copy of `theories/` in which `Parameter CT` is replaced by the definition in [`box/table.v.in`](box/table.v.in), and adds [`box/BoxOk.v`](box/BoxOk.v). The proofs in `theories/` can't look inside the opaque `CT`, so they compile unchanged for the concrete table. `BoxOk.v` proves `CT_ok` for it, applies `progress_holds` and `subject_reduction_holds`, and prints their assumptions; the script fails unless each is closed, with no axioms left. CI runs it too.

The table has one class, with a covariant type parameter, a field and a method:

```java
class Box<+X extends Object> extends Object {
  X f;
  X get() { return this.f; }
}
```

[`box/BoxRun.v`](box/BoxRun.v) then uses the class in a program. `new Box<Object>(new Object()).get()` has type `Object` (`call_typing`) and reduces to `new Object()` in two steps (`call_runs`), first replacing the call by `get`'s body and then reading the field. `box_covariant` proves that `Box<Box<Object>>` is a subtype of `Box<Object>`, which holds because `Box`'s parameter is covariant.

## Stepping through the example

These files only compile in such a copy, so an editor that opens them where they are reports errors, such as "Unable to locate library BoxOk with prefix VarJ". To step through them, run

```sh
make example-edit
```

and open `examples/box/build/theories/BoxRun.v` (or `BoxOk.v`) instead. It builds the copy in `examples/box/build/`, which git ignores, and keeps it. The two files there are links, so editing them edits the originals; the other files are copies. Run it again after changing `theories/` or the class table. `make clean` removes the copy. With Claude Code, `/walkthrough the Box program` does this for you.

## Adding an example
To add an example, make a folder with a `table.v.in` that defines `CT` (and anything it uses) and `.v` files whose `Print Assumptions` should all be closed, and run `scripts/check_example.sh FOLDER`.
