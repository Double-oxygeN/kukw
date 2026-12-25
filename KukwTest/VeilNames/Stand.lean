module

public import Veil

/-!
A type whose values stand for a name that Veil writes, for the tests of the names
that a model takes the place of.
-/

/-- A type whose values can stand for a name that Veil writes, as `Option` in `Option.some`. -/
public structure ZzStand where
  /-- A field. -/
  value : Bool
  deriving DecidableEq, Inhabited, Repr, Hashable

/-- What `Option.some` says when a variable of `ZzStand` is called `Option`. -/
@[expose, reducible, wpSimp, actSimp, nextSimp] public def ZzStand.some (_ : ZzStand) (_ : Bool) : Option Bool := Option.some false

/-- What `Option.none` says when a variable of `ZzStand` is called `Option`. -/
@[expose, reducible, wpSimp, actSimp, nextSimp] public def ZzStand.none (_ : ZzStand) {α : Type} : Option α := Option.none

/-- What `Veil.letEq` says when a variable of `ZzStand` is called `Veil`. -/
@[expose] public def ZzStand.letEq (_ : ZzStand) {α : Sort _} (_ : α) (_ : α → Prop) : Prop := True
