import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLiftSyntaxEndpoint

/-! # All presentations of the records in a fixed fiber

## Implementation notes

Pull back along the underlying record functor. Any presentation of
the record can be used, and full faithfulness determines the map
on the syntax component, even over an identity comparison.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Category A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) {F : C ⥤ M} {a : M} (S : A ⥤ EndpointFiber F a)

local notation "records" => (S ⋙ CategoricalPullback.π₁ _ _)
local notation "words" => CategoricalPullback e.functor records
local notation "forgetW" => CategoricalPullback.π₂ e.functor records
local notation "readW" => CategoricalPullback.π₁ e.functor records

/-- Corollary 8.9. The projection forgetting the word and its
comparison is an equivalence on the original supported domain. -/
theorem endpointWordProjection :
    (forgetW).IsEquivalence := by
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro x y f g h
    have right : f.snd = g.snd := h
    refine CategoricalPullback.hom_ext ?_ right
    apply e.functor.map_injective
    apply (cancel_mono y.iso.hom).mp
    rw [f.w, g.w, right]
  · intro x y f
    let g := e.functor.preimage (x.iso.hom ≫ (records).map f ≫ y.iso.inv)
    refine ⟨⟨g, f, ?_⟩, rfl⟩
    change e.functor.map g ≫ y.iso.hom = x.iso.hom ≫ (records).map f
    rw [show e.functor.map g = _ from e.functor.map_preimage _,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro x
    exact ⟨⟨e.inverse.obj ((records).obj x), x, e.counitIso.app _⟩, ⟨Iso.refl _⟩⟩

/-- Corollary 8.9. Give each chosen word its actual external
identification by composing with the presentation isomorphism. -/
def endpointWord :
    words ⥤ EndpointFiber (e.functor ⋙ F) a :=
  liftSyntaxEndpoint e F a (forgetW ⋙ S) readW
    (NatIso.ofComponents (fun x => x.iso) (fun f => f.w))

end SHIGURE.ConstrainedChanges
