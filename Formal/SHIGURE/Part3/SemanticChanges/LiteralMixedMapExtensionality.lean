import Formal.SHIGURE.Part3.SemanticChanges.FixedModelVariableExtensionality
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFixedMaps

/-! # Actual mixed arrows determined by their two original endpoint arrows

Construction 7.5 uses one shared fixed sort family and the two independent
nonfixed sort families. Definition 2.2 fixes the shared components, while
the two original endpoint restrictions recover every remaining component.
This supplies the uniqueness of comparison arrows used in Theorem 7.6,
for every actual mixed fixed-model arrow and every original carrier value.
-/

universe u

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Structure-map API helper: equality at all values of one sort transports along its literal equality with another sort. -/
private theorem points_at_equal_sort {S : Signature.{u}} (U V : Structure S)
    (g h : StructureMap U V) {s t : S.SortType} (same : s = t)
    (points : ∀ x : U.carrier s, g.onSort s x = h.onSort s x) :
    ∀ x : U.carrier t, g.onSort t x = h.onSort t x := by
  cases same
  exact points

/-- Theorem 7.6 comparison-arrow uniqueness API: every actual mixed FixedHom is determined by its two whole endpoint FixedHoms. The shared components are fixed by Definition 2.2, and the two equalities are exactly the endpoint comparison data of Construction 7.5. -/
theorem mixedMap_ext (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    {g h : FixedModel.Hom C C'}
    (source : readSourceMap f D g = readSourceMap f D h)
    (target : readTargetMap f D g = readTargetMap f D h) : g = h := by
  have sourcePoints (s : P.theory.signature.SortType)
      (x : C.model.obj.carrier (leftSort P Q s)) :
      g.modelHom.hom.onSort (leftSort P Q s) x =
        h.modelHom.hom.onSort (leftSort P Q s) x := by
    calc
      _ = (readSourceMap f D g).modelHom.hom.onSort s x :=
        (readSourceMap_apply f D g s x).symm
      _ = (readSourceMap f D h).modelHom.hom.onSort s x :=
        congrArg (fun m : FixedModel.Hom (readSource f D C) (readSource f D C') =>
          m.modelHom.hom.onSort s x) source
      _ = _ := readSourceMap_apply f D h s x
  have targetPoints (s : Q.theory.signature.SortType)
      (x : C.model.obj.carrier (rightSort P Q s)) :
      g.modelHom.hom.onSort (rightSort P Q s) x =
        h.modelHom.hom.onSort (rightSort P Q s) x := by
    calc
      _ = (readTargetMap f D g).modelHom.hom.onSort s x :=
        (readTargetMap_apply f D g s x).symm
      _ = (readTargetMap f D h).modelHom.hom.onSort s x :=
        congrArg (fun m : FixedModel.Hom (readTarget f D C) (readTarget f D C') =>
          m.modelHom.hom.onSort s x) target
      _ = _ := readTargetMap_apply f D h s x
  apply FixedModel.Hom.ext_variable
  intro s nonfixed
  cases s with
  | inl k => exact False.elim (nonfixed ⟨k, rfl⟩)
  | inr s =>
    cases s with
    | inl b =>
      exact points_at_equal_sort C.model.obj C'.model.obj g.modelHom.hom h.modelHom.hom
        (left_nonfixed P.names.val.onSort Q.names.val.onSort b) (sourcePoints b.val)
    | inr c =>
      exact points_at_equal_sort C.model.obj C'.model.obj g.modelHom.hom h.modelHom.hom
        (right_nonfixed P.names.val.onSort Q.names.val.onSort c) (targetPoints c.val)

end SHIGURE.SemanticChanges.LiteralMixed
