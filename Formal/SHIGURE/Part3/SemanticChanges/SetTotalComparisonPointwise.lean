import Formal.SHIGURE.Part3.SemanticChanges.SetTotalComparisonData
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalTotal

/-! # Original carrier components of the total comparison equation

For Theorem 7.6 in the set realization, equality of state arrows is
characterized on every original source sort and every original carrier
element. Both κ transports remain in the state expressions; the separate
theory-square transport becomes its actual carrier cast. Quotient theory
arrows are read through `Theory.sortMap`, with the actual pullback carrier
identifications retained.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- Pullback readout in the original target carrier, reversed to expose the
component of any actual model map without choosing an interpretation. -/
theorem modelPullback_map_apply_cast {S T : Theory.{u}} (f : S ⟶ T)
    {B C : Model T} (g : B ⟶ C) (s : S.signature.SortType)
    (x : ((Theory.modelPullback f).obj B).obj.carrier s) :
    (((Theory.modelPullback f).map g).hom.onSort s x) =
      cast (Theory.modelPullback_carrier f C s).symm
        (g.hom.onSort (Theory.sortMap f s)
          (cast (Theory.modelPullback_carrier f B s) x)) := by
  have point := congrArg (cast (Theory.modelPullback_carrier f C s).symm)
    (Theory.modelPullback_map_apply f g s x)
  simpa only [cast_cast, cast_eq] using point

namespace SetTotalComparisonData

variable {X₀ X₁ Y₀ Y₁ : TotalModel.{u}}

/-- The left state retains the original state of `h` and the whole original
comparison `b`; both carrier identifications and its actual κ are displayed. -/
theorem leftState_apply (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (s : X₀.base.signature.SortType) (x : X₀.fiber.obj.carrier s) :
    (d.leftState h).hom.onSort s x =
      cast (congrArg (fun M : Model X₀.base => M.obj.carrier s)
        (congrArg (fun F : Model Y₁.base ⥤ Model X₀.base => F.obj Y₁.fiber)
          (Theory.modelPullback_comp h.base d.2.1.hom)).symm)
        (cast (Theory.modelPullback_carrier h.base
          ((Theory.modelPullback d.2.1.hom).obj Y₁.fiber) s).symm
          (d.2.2.2.hom.hom.onSort (Theory.sortMap h.base s)
            (cast (Theory.modelPullback_carrier h.base X₁.fiber s)
              ((TotalModel.state h).hom.onSort s x)))) := by
  simp only [leftState, Model.comp_apply (T := X₀.base), Model.eqToHom_apply (T := X₀.base)]
  rw [modelPullback_map_apply_cast]

/-- The right state retains the original source comparison `a` and the
original state of `h'`, including its quotient pullback casts and actual κ. -/
theorem rightState_apply (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h' : Y₀ ⟶ Y₁) (s : X₀.base.signature.SortType) (x : X₀.fiber.obj.carrier s) :
    (d.rightState h').hom.onSort s x =
      cast (congrArg (fun M : Model X₀.base => M.obj.carrier s)
        (congrArg (fun F : Model Y₁.base ⥤ Model X₀.base => F.obj Y₁.fiber)
          (Theory.modelPullback_comp d.1.hom h'.base)).symm)
        (cast (Theory.modelPullback_carrier d.1.hom
          ((Theory.modelPullback h'.base).obj Y₁.fiber) s).symm
          ((TotalModel.state h').hom.onSort (Theory.sortMap d.1.hom s)
            (cast (Theory.modelPullback_carrier d.1.hom Y₀.fiber s)
              (d.2.2.1.hom.hom.onSort s x)))) := by
  simp only [rightState, Model.comp_apply (T := X₀.base), Model.eqToHom_apply (T := X₀.base)]
  rw [modelPullback_map_apply_cast]

/-- Theorem 7.6's state equation is equivalent to all original source
components, after the explicit carrier cast from the theory equation. -/
theorem stateSquare_iff_forall (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h') :
    d.StateSquare h h' q ↔
      ∀ (s : X₀.base.signature.SortType) (x : X₀.fiber.obj.carrier s),
        cast (congrArg
          (fun k : X₀.base ⟶ Y₁.base =>
            ((Theory.modelPullback k).obj Y₁.fiber).obj.carrier s) q.symm)
          ((d.rightState h').hom.onSort s x) = (d.leftState h).hom.onSort s x := by
  constructor
  · intro same s x
    have point := congrArg (fun k => k.hom.onSort s x) same
    simpa only [Model.comp_apply (T := X₀.base), Model.eqToHom_apply (T := X₀.base)] using point
  · intro same
    apply Model.hom_ext
    intro s x
    simpa only [Model.comp_apply (T := X₀.base), Model.eqToHom_apply (T := X₀.base)] using same s x

/-- The same component characterization applies to the actual raw state
square, retaining all four original isomorphisms in the literal Σ input. -/
theorem raw_stateSquare_iff_forall (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h') :
    d.toRaw.StateSquare h h' q ↔
      ∀ (s : X₀.base.signature.SortType) (x : X₀.fiber.obj.carrier s),
        cast (congrArg
          (fun k : X₀.base ⟶ Y₁.base =>
            ((Theory.modelPullback k).obj Y₁.fiber).obj.carrier s) q.symm)
          ((d.rightState h').hom.onSort s x) = (d.leftState h).hom.onSort s x := by
  rw [← d.stateSquare_iff h h' q, d.stateSquare_iff_forall h h' q]

/-- The complete total square is equivalent to the literal theory equation
and the equation at every original source sort and carrier element. -/
theorem square_iff_forall (d : SetTotalComparisonData X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    d.toRaw.source.toHom ≫ h' = h ≫ d.toRaw.target.toHom ↔
      ∃ q : d.TheorySquare h h',
        ∀ (s : X₀.base.signature.SortType) (x : X₀.fiber.obj.carrier s),
          cast (congrArg
            (fun k : X₀.base ⟶ Y₁.base =>
              ((Theory.modelPullback k).obj Y₁.fiber).obj.carrier s) q.symm)
            ((d.rightState h').hom.onSort s x) = (d.leftState h).hom.onSort s x := by
  rw [← d.square_iff h h']
  exact exists_congr fun q => d.stateSquare_iff_forall h h' q

/-- For a primitive change, the left comparison uses exactly its original
`H_s` value; quotient pullback and compositor casts are still explicit. -/
theorem leftState_primitive_apply {S T : Theory.{u}} {i : Interpretation S T}
    {A : Model S} {B : Model T}
    (d : SetTotalComparisonData (TotalModel.ofModel S A) (TotalModel.ofModel T B) Y₀ Y₁)
    (H : PrimitiveModelMap i A B) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (d.leftState H.toTotalHom).hom.onSort s x =
      cast (congrArg (fun M : Model S => M.obj.carrier s)
        (congrArg (fun F : Model Y₁.base ⥤ Model S => F.obj Y₁.fiber)
          (Theory.modelPullback_comp (Theory.ofInterpretation i) d.2.1.hom)).symm)
        (cast (Theory.modelPullback_carrier (Theory.ofInterpretation i)
          ((Theory.modelPullback d.2.1.hom).obj Y₁.fiber) s).symm
          (d.2.2.2.hom.hom.onSort (Theory.sortMap (Theory.ofInterpretation i) s)
            (cast (Theory.modelPullback_carrier (Theory.ofInterpretation i) B s)
              (H.onSort s x)))) := by
  simpa only [PrimitiveModelMap.toTotalHom_apply] using d.leftState_apply H.toTotalHom s x

/-- For a primitive target change, the right comparison uses exactly its
original `H'_s` value, with quotient pullback and actual κ casts displayed. -/
theorem rightState_primitive_apply {S T : Theory.{u}} {i : Interpretation S T}
    {A : Model S} {B : Model T}
    (d : SetTotalComparisonData X₀ X₁ (TotalModel.ofModel S A) (TotalModel.ofModel T B))
    (H : PrimitiveModelMap i A B)
    (s : X₀.base.signature.SortType) (x : X₀.fiber.obj.carrier s) :
    (d.rightState H.toTotalHom).hom.onSort s x =
      cast (congrArg (fun M : Model X₀.base => M.obj.carrier s)
        (congrArg (fun F : Model T ⥤ Model X₀.base => F.obj B)
          (Theory.modelPullback_comp d.1.hom (Theory.ofInterpretation i))).symm)
        (cast (Theory.modelPullback_carrier d.1.hom
          ((Theory.modelPullback (Theory.ofInterpretation i)).obj B) s).symm
          (H.onSort (Theory.sortMap d.1.hom s)
            (cast (Theory.modelPullback_carrier d.1.hom A s)
              (d.2.2.1.hom.hom.onSort s x)))) := by
  simpa only [PrimitiveModelMap.toTotalHom_apply] using d.rightState_apply H.toTotalHom s x

end SetTotalComparisonData
end SHIGURE.SemanticChanges
