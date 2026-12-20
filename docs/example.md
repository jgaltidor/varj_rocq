# What VarJ covers: an example

VarJ contains all of TameFJ, so the soundness proof covers Java wildcards (`? extends`, `? super`, `?`), wildcard capture, and type and method type parameters with bounds, plus definition-site variance on top. The program below uses each of them. It's Java with VarJ's variance annotations (`+X`, `-X`), written in VarJ's Featherweight Java style: fields are immutable (so `set` returns a new `Cell`), each class implicitly has a constructor that takes all its fields in order, and a method body is a single `return`. It is an illustration, not a program checked in Rocq.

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
