import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeTotalRecovery

/-! # Original carrier readout across all primitive representative classes

The primitive relation is characterized on every original sort and carrier
element. Recovering any actual total arrow retains each original state value,
with the dependent carrier cast displayed rather than a representative choice.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

namespace PrimitiveChangeRepresentative

variable {S T : Theory.{u}} {A : Model S} {B : Model T}

/-- The primitive relation is exactly mutual derivability and equality of all
original carrier values after its induced sort cast. -/
theorem related_iff_forall (X Y : PrimitiveChangeRepresentative A B) :
    Related X Y ↔ ∃ same : X.1.Equivalent Y.1,
      ∀ (s : S.signature.SortType) (x : A.obj.carrier s),
        cast (congrArg B.obj.carrier (congrFun same.onSort_eq s)) (X.2.onSort s x) =
          Y.2.onSort s x := by
  constructor
  · rintro ⟨same, h⟩
    refine ⟨same, ?_⟩
    intro s x
    exact congrArg (fun H => PrimitiveModelMap.onSort H s x) h
  · rintro ⟨same, h⟩
    exact ⟨same, PrimitiveModelMap.ext h⟩

end PrimitiveChangeRepresentative

namespace PrimitiveChangeQuotient

variable {S T : Theory.{u}} {A : Model S} {B : Model T}

/-- Recovery of an arbitrary actual total arrow retains every original source
state value with the carrier cast determined by its recovered theory equality. -/
theorem ofTotalHom_apply (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state (ofTotalHom f).toTotalHom).hom.onSort s x =
      cast (congrArg
        (fun k : S ⟶ T => ((Theory.modelPullback k).obj B).obj.carrier s)
        (ofTotalHom_theory f).symm) ((TotalModel.state f).hom.onSort s x) := by
  have state := Pseudofunctor.CoGrothendieck.Hom.congr (toTotalHom_ofTotalHom f)
  have point := congrArg (fun h => h.hom.onSort s x) state
  simpa only [Model.comp_apply (T := S), Model.eqToHom_apply (T := S)] using point

/-- At any explicitly supplied primitive input, recovery retains its entire
original carrier family pointwise, including a possibly partial signature. -/
theorem ofTotalHom_primitive_apply {i : Interpretation S T}
    (H : PrimitiveModelMap i A B) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state (ofTotalHom H.toTotalHom).toTotalHom).hom.onSort s x =
      cast (congrArg
        (fun k : S ⟶ T => ((Theory.modelPullback k).obj B).obj.carrier s)
        (ofTotalHom_theory H.toTotalHom).symm) (H.onSort s x) :=
  ofTotalHom_apply H.toTotalHom s x

end PrimitiveChangeQuotient
end SHIGURE.SemanticChanges
