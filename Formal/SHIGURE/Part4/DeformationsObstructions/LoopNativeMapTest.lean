import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeTest

/-! # The groupoid equivalence on the split cover of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Native.Test

/-- Use the Boolean order to choose the increasing pair of the split
cover when comparing automorphisms through the equivalence. -/
local instance mapTestOrder : LinearOrder primitiveCover.Index := inferInstanceAs (LinearOrder Bool)

/-- The primitive-only model witnesses an object on the global side. -/
def sourceObject : Global (diagram primitiveCover localModel) := ⟨both,⟨identify⟩⟩

/-- The actual automorphisms of the primitive model are identified
with the arrows at the corresponding coherent correction. -/
def comparisons :
    (sourceObject ⟶ sourceObject) ≃
      ((equivalence primitiveCover localModel identify.induced).functor.obj sourceObject ⟶
       (equivalence primitiveCover localModel identify.induced).functor.obj sourceObject) :=
  (equivalence primitiveCover localModel identify.induced).fullyFaithfulFunctor.homEquiv

/-- The same split cover also accepts two identity operations. -/
private def bits : Models withoutLaw :=
  ⟨ContextStructure.ofStructure withoutLaw identities,
    fun name => (law_omitted name.val.val name.property).elim⟩

/-- A simultaneous Boolean exchange preserves both unary graphs. -/
private def flipBits : bits ⟶ bits :=
  ObjectProperty.homMk (show ContextStructure.Hom
      (ContextStructure.ofStructure withoutLaw identities)
      (ContextStructure.ofStructure withoutLaw identities) from {
    onSort := fun _ h x => cast (selectedCarrier_kept identities.carrier h).symm
      (!selectedMap withoutLaw identities.carrier _ h x)
    relation_mem := fun r => nomatch r
    domain_mem := fun p => nomatch p
    graph_mem := by
      intro op kept e y he
      cases op with
      | total f =>
        rw [ContextStructure.ofStructure_graph_iff, Structure.graph_total_iff] at he ⊢
        have eq : e .here = y := (selectedMap_bijective (U := withoutLaw)
          identities.carrier () sort_covered).1 (a₁ := e .here) (a₂ := y) he
        subst y
        rfl
      | partialOp p => exact nomatch p
      | quantity q => exact nomatch q })

/-- The exchange acts by negating the selected bit. -/
private theorem flip_apply (s : presentation.signature.SortType)
    (h : Declaration.sort s ∈ withoutLaw.declarations) (x : bits.obj.carrier s) :
    Models.onSort flipBits s h x =
      cast (selectedCarrier_kept identities.carrier h).symm
        (!selectedMap withoutLaw identities.carrier s h x) := rfl

/-- The exchange is its own inverse. -/
private theorem flip_twice : flipBits ≫ flipBits = 𝟙 bits := by
  apply Models.hom_ext
  intro s h x
  simp only [Models.comp_onSort, Models.id_onSort, flip_apply, selectedMap_apply,
    cast_cast, cast_eq, Bool.not_not]

/-- Restrict a nonidentity invertible arrow on the split cover, then
recover the very same arrow by descent. -/
theorem swap_recovered :
    ∃ (x : Core (Models withoutLaw)) (f : x ⟶ x), f ≠ 𝟙 x ∧
      let p := fun i => x.of.restrict (primitiveCover.subset i)
      let v := view primitiveCover p
      descend primitiveCover p (x := x) (y := x) _
        (v.matching (x := x) (y := x) f) = f := by
  let x : Core (Models withoutLaw) := ⟨bits⟩
  let f : x ⟶ x := .mk ⟨flipBits,flipBits,flip_twice,flip_twice⟩
  refine ⟨x, f, ?_, ?_⟩
  · intro hf
    have h : flipBits = 𝟙 bits := congrArg (fun a : x ⟶ x => a.iso.hom) hf
    let e := selectedCarrier_kept identities.carrier sort_covered
    have bad := congrArg (fun a : bits ⟶ bits =>
      cast e (Models.onSort a () sort_covered (cast e.symm true))) h
    simp only [flip_apply, Models.id_onSort, selectedMap_apply, cast_cast, cast_eq] at bad
    cases bad
  · let p := fun i => x.of.restrict (primitiveCover.subset i)
    exact (view primitiveCover p).separated (x := x) (y := x) (descent primitiveCover p)
      _ f (recover primitiveCover p (x := x) (y := x) _ _)

end Native.Test

end SHIGURE.Banded.Loop
