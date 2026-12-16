import Mathlib.Logic.Equiv.Basic

/-!
# Restriction of a lift to its specified component

The coefficient map keeps both discrete labels. Equality with a chosen
reduction therefore selects a single chart even in an infinite family.
-/

noncomputable section
namespace SHIGURE.ConditionalLift
universe u v w t s

/-- A family map keeping the discrete label unchanged. -/
def over {I : Type u} {X : I → Type v} {Y : I → Type w} (f : ∀ i, X i → Y i) :
    (Σ i, X i) → Σ i, Y i := fun x => ⟨x.1, f x.1 x.2⟩

/-- A lift in a disjoint union uniquely belongs to the same component as its reduction. -/
def sameComponent {I : Type u} {X : I → Type v} {Y : I → Type w}
    (f : ∀ i, X i → Y i) (i : I) (y : Y i) :
    {x : X i // f i x = y} ≃ {x : Σ j, X j // over f x = ⟨i, y⟩} := by
  let g : {x : X i // f i x = y} → {x : Σ j, X j // over f x = ⟨i, y⟩} :=
    fun x => ⟨⟨i, x.val⟩, congrArg (Sigma.mk i) x.property⟩
  refine Equiv.ofBijective g ⟨fun x z h =>
    Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2), ?_⟩
  rintro ⟨⟨j, x⟩, h⟩
  have e : j = i := congrArg Sigma.fst h
  subst j
  exact ⟨⟨x, eq_of_heq (Sigma.mk.inj h).2⟩, rfl⟩

/-- Compare with a fiber defined by reading the original marked semantic data.
Only the coefficient action on its coordinates is needed, and the coordinate
readout of the reduction must be injective. -/
def readFiber {X : Type u} {Y : Type v} {U : Type w} {V : Type t} {C : Type s}
    (e : X ≃ U) (r : Y ≃ V) (f : X → Y) (test : U → C) (obs : V → C)
    (inj : Function.Injective obs) (square : ∀ x, test (e x) = obs (r (f x))) (y : Y) :
    {x : X // f x = y} ≃ {x : U // test x = obs (r y)} :=
  e.subtypeEquiv (fun x => by rw [square, inj.eq_iff, r.injective.eq_iff])

end SHIGURE.ConditionalLift
