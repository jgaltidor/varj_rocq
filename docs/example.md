# What VarJ covers: examples

VarJ contains all of TameFJ, so the soundness proof covers Java wildcards (`? extends`, `? super`, `?`), wildcard capture, and type and method type parameters with bounds, plus definition-site variance on top. The program below uses each of them. It's Java with VarJ's variance annotations (`+X`, `-X`, written as in Scala; C# writes `out X` and `in X`), written in VarJ's Featherweight Java style: fields are immutable (so `set` returns a new `Cell`), each class implicitly has a constructor that takes all its fields in order, and a method body is a single `return`. It is an illustration, not a program checked in Rocq; [the Box example](../examples/README.md) is a smaller one that is.

```java
class Animal extends Object { }
class Dog extends Animal { }

// Definition-site variance. A Source only hands out Xs, so it is declared
// covariant (+): Source<Dog> <: Source<Animal>.
class Source<+X extends Object> extends Object {
  X item;
  X get() { return this.item; }
}

// A Sink only takes Xs in, so it is contravariant (-): Sink<Animal> <: Sink<Dog>.
class Sink<-X extends Object> extends Object {
  Object put(X x) { return x; }
}

// A Cell both reads and writes X, so it can only be invariant.
class Cell<X extends Object> extends Object {
  X val;
  X get() { return this.val; }
  Cell<X> set(X v) { return new Cell<X>(v); }
}

class Client extends Object {
  // Definition-site variance at work: no wildcards needed.
  Animal fromSource(Source<Animal> s) { return s.get(); }
  Animal fromDogs(Source<Dog> s) { return this.fromSource(s); }
  Object feedDog(Sink<Dog> k, Dog d) { return k.put(d); }
  Object feedAnimals(Sink<Animal> k, Dog d) { return this.feedDog(k, d); }

  // Use-site variance: wildcards are existential types, so
  // Cell<? extends Animal> is ∃X→[⊥-Animal].Cell<X>,
  // and Cell<? super Dog> is ∃X→[Dog-Object].Cell<X>.
  Animal read(Cell<? extends Animal> c) { return c.get(); }
  Cell<? super Dog> write(Cell<? super Dog> c, Dog d) { return c.set(d); }

  // Wildcard capture: calling copy on a Cell<?> infers Y as the Cell's hidden element type.
  <Y extends Object> Cell<Y> copy(Cell<Y> c) { return new Cell<Y>(c.get()); }
  Cell<?> copyAny(Cell<?> c) {
    // In VarJ's syntax: this.<★>copy(c), where ★ passes the unknown
    // type (the ? in c's type) that copy's type parameter Y is bound to.
    return this.copy(c);
  }

  // The two kinds combine: Cell<? extends Dog> <: Cell<? extends Animal> by a wildcard,
  // and Source's covariance lifts that through Source<...>.
  Source<Cell<? extends Animal>> widen(Source<Cell<? extends Dog>> s) { return s; }
}
```

In VarJ's formal syntax a call writes its type arguments explicitly, and an inferred one is written ★, as in `copyAny`. [VarJ's rules in Rocq](rules.md) gives each rule's Rocq definition. One change there affects what can be captured: a method type variable is inferred only where it is a direct type argument at an invariant position, like `Y` in `Cell<Y>` above ([deviation 9](rules.md#deviations-from-the-paper)).

## Types Java can't write

Wildcard capture can give an expression a type that Java's syntax can't write: it is *expressible* as an existential type but not *denotable* in Java. TameFJ's paper shows this with its example 2 (top of page 4 of the [full version](https://ncameron.org/papers/cameron_ecoop08_full.pdf)). Here it is in the same style as above; like `Cell`, `List` and `Pair` have no variance annotations, so they are invariant, as in Java.

```java
class Boolean extends Object { }
class List<X extends Object> extends Object { X head; }
class Pair<X extends Object, Y extends Object> extends Object { X fst; Y snd; }

class Capture extends Object {
  <X extends Object> Pair<X, X> make(List<X> x) {
    return new Pair<X, X>(x.head, x.head);
  }
  <X extends Object> Boolean compare(Pair<X, X> x) { return new Boolean(); }

  Boolean m(Pair<?, ?> p, List<?> b) {
    // this.compare(p);  // 1: rejected
    // In VarJ's syntax: this.<★>compare(this.<★>make(b))
    return this.compare(this.make(b));  // 2: OK
  }
}
```

- **Call 2 type checks.** `b`'s type `List<?>` is ∃Z→[⊥-Object].List\<Z>. Typing `this.make(b)` opens it and binds `make`'s `X` to Z, so the call has type Pair<Z,Z>, with Z in the call's output context. To pass this as an argument, subsumption packs it into ∃Z→[⊥-Object].Pair<Z,Z>: a pair whose two components have the same unknown type. Java has no syntax for this type, since `Pair<?, ?>` would forget that the two are the same. Typing the call of `compare` opens the type again and binds `compare`'s `X` to Z, and the result type, `Boolean`, doesn't mention Z.
- **Call 1 doesn't.** `p`'s type `Pair<?, ?>` is ∃Z₁,Z₂→[⊥-Object].Pair<Z₁,Z₂>, whose two wildcards may hide different types. Since `Pair` is invariant, Pair<Z₁,Z₂> is a subtype of Pair<T,T> only if Z₁ and Z₂ are both equivalent to T, and nothing relates Z₁ to Z₂, so no T works.

`Pair` has to be invariant here. Its fields are read-only, so VarJ would also accept it declared as `Pair<+X, +Y>`. But then Pair<Z,Z> would be a subtype of Pair<T,T> for every supertype T of Z, `Object` included, so the argument wouldn't fix `compare`'s `X`, and capture couldn't infer it. Call 2 would then type check only with an explicit type argument, as in `this.<Object>compare(...)`, which doesn't need the type Java can't write. The same goes for `List` and `make`.

In Rocq, these steps are the rules `T_Invk` (whose arguments are typed with an empty output context, so the packing is a `T_Subs` step), `matches` and `T_Subs` in `theories/Typing.v`. Each of `make`'s and `compare`'s `X` is a direct type argument of an invariant class in its parameter's type, so capture is allowed for it under [deviation 9](rules.md#deviations-from-the-paper). As with the first example, this typing is checked by hand against those rules, not in Rocq. Since the program is well typed, the soundness theorems apply to it, as to every well-typed program.
