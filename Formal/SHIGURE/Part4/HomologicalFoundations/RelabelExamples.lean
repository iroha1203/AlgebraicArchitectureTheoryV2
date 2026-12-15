import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelVertex

/-! # Splitting after free extension of a nonadditive section (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Third
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i : ℕ)

/-- This section acts on absolute forms even when the underlying
extra degeneracy cannot be induced by an algebra map. -/
theorem split_example [Nontrivial A] (n : ℕ) :
    (Tower.absolute A).map (split f i n) ≫
      (Tower.absolute A).map (lift (toPoint (pair f i 1)) (n+1)) = 𝟙 _ ∧
    ¬ ∃ s : A →ₐ[k] (pair f i 1).Q, ∀ x, s x = name (target f i) 0 x := by
  constructor
  · rw [← Functor.map_comp, split_lift, CategoryTheory.Functor.map_id]
  · rintro ⟨s, hs⟩
    letI : Nontrivial (stage B i) :=
      ⟨⟨0, 1, fun e => zero_ne_one (α := A) (by
        simpa using congrArg (firstAug f i) e)⟩⟩
    exact name_zero_ne (target f i) 0 ((hs 0).symm.trans (map_zero s))

end SHIGURE.Transitivity.Relabel
