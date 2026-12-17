import Formal.SHIGURE.Part4.Ariadne.PinContextJoin
import Formal.SHIGURE.Part4.Ariadne.StrictPairData
import Formal.SHIGURE.Part4.Ariadne.ExposeData
import Formal.SHIGURE.Part4.Ariadne.RepairGroupoid

/-! # Strict composition of affine repairs in Proposition 11.10

## Implementation notes

Each repair groupoid already imposes its own permissions, so the
strict pullback uses both full object sets. Reading vectors on shared
edges lets distinct presentations use the same coordinates. Reading
only objects would discard the vertex labels required by Theorem 11.9.
-/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open CategoryTheory Quiver AffineTower
universe u v w t r s i j m n l o
variable {I : Type i} [Groupoid.{j} I] {J : Type m} [Groupoid.{n} J]

/-- Proposition 11.10, object comparison. Forgetting the two trivial
membership proofs identifies strict pairs with the witnesses in `Join`. -/
def strictJoin {B : Type*} {G : Type*} [Group G] (f : I ⥤ Expose.Reading B G)
    (g : J ⥤ Expose.Reading B G) :
    StrictPair.Pair f g Set.univ Set.univ ≃
      Join (fun x => (f.obj x).value) (fun y => (g.obj y).value) where
  toFun p := ⟨(p.left, p.right), congrArg Expose.Reading.value p.same⟩
  invFun p := ⟨p.val.1, p.val.2, Set.mem_univ _, Set.mem_univ _,
    congrArg (fun z => (⟨z⟩ : Expose.Reading B G)) p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {V : Type u} [Quiver.{v} V] {W : Type l} [Quiver.{o} W]
  {K : Cells.{l,o,r,s} W} (D : Layout K)
  {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge W → (A ≃ᵃ[k] A)) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

section
variable (S : Set D.Candidate) (a : Edge V → Edge W) (b : V → W)

/-- Proposition 11.10, restriction to the specified shared names.
The domain enforces the internal scope, including all forbidden zeros. -/
def reading : Repair (frame L R K c align) D S ⥤
    Expose.Reading (Edge V → A) (V → Vertical (linear k A) (point k A)) where
  obj p := ⟨value D L R c align p ∘ a⟩
  map f x := f.app (b x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Theorem 11.9 API for `reading`. The shared label retains the
original vertical automorphism even for a self-reidentification. -/
theorem reading_map {p q : Repair (frame L R K c align) D S} (f : p ⟶ q) (x : V) :
    Expose.label ((reading D L R c align S a b).map f) x = f.app (b x) := rfl

/-- Proposition 11.10, elimination of the internal variables of an
affine region against any external groupoid with the same readings. -/
theorem strict_reading_iff
    (g : J ⥤ Expose.Reading (Edge V → A) (V → Vertical (linear k A) (point k A))) :
    Nonempty (StrictPair.Pair (reading D L R c align S a b) g Set.univ Set.univ) ↔
      (Set.range (fun p : Repair (frame L R K c align) D S => value D L R c align p ∘ a) ∩
        Set.range (fun y => (g.obj y).value)).Nonempty :=
  (strictJoin (reading D L R c align S a b) g).nonempty_congr.trans (join_iff _ _)

end

variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)

/-- Proposition 11.10, the point environment exposes exactly its
original edge names and keeps every original vertex. -/
def pinReading : Repair (pin D L R c align p) (layout D) (scope D S) ⥤
    Expose.Reading (Edge W → A) (W → Vertical (linear k A) (point k A)) :=
  reading (layout D) (source D L) (reference D R (value D L R c align p))
    (compareAt D c) (aligned D R (value D L R c align p) align) (scope D S)
    (old D) (fun x => ⟨x⟩)

/-- Proposition 11.10, the strict pullback with the actual point
environment tests membership of its prescribed correction. -/
theorem strict_pin
    (f : I ⥤ Expose.Reading (Edge W → A) (W → Vertical (linear k A) (point k A))) :
    Nonempty (StrictPair.Pair f (pinReading D L R c align p) Set.univ Set.univ) ↔
      value D L R c align p ∈ Set.range (fun x => (f.obj x).value) :=
  (strictJoin f (pinReading D L R c align p)).nonempty_congr.trans
    (join_pin D L R c align p (fun x => (f.obj x).value))

end SHIGURE.Ariadne.Pin
