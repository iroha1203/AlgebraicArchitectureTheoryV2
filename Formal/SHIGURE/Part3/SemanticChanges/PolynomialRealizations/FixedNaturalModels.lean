import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedPolynomialReducts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearChanges
import Formal.SHIGURE.Part1.FixedModels
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Natural models with an actual fixed reduct

Proposition 7.9's coefficient condition constructs the actual fixed-data
objects of Definition 2.2 at every coefficient algebra. Conversely, the
existence of these objects with the original underlying model recovers every
fixed coefficient equation.

## Implementation notes

Fixed data is an independently supplied natural structure. The construction
uses equality of entire named reducts, including primitive values. For arrows,
the original all-algebra fixed-sort condition supplies the identity components
required by the existing fixed-model category. Exact rank identifications are
retained in the actual carrier casts.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R : Type u} [CommRing R] {T : Theory.{u}} {S : Signature.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty S.Rel] [IsEmpty S.Partial]
  {rank : T.signature.SortType → ℕ} {fixedRank : S.SortType → ℕ}

/-- Proposition 7.9's coefficient equations give the actual Definition 2.2 object. -/
def NaturalModel.toFixedModel (A : NaturalModel R T rank)
    (names : Subsignature S T.signature)
    (same : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixed : FixedPolynomialReduct names.val same A.val D)
    (U : Type u) [CommRing U] [Algebra R U] : FixedModel T names (D.toStructure U) where
  model := A.evaluate U
  fixed := (fixedPolynomialReduct_iff_actual_reduct names.val same A.val D).1 fixed U

/-- API normal form: constructing fixed data retains the independently chosen model. -/
@[simp] theorem NaturalModel.toFixedModel_model (A : NaturalModel R T rank)
    (names : Subsignature S T.signature)
    (same : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixed : FixedPolynomialReduct names.val same A.val D)
    (U : Type u) [CommRing U] [Algebra R U] :
    (A.toFixedModel names same D fixed U).model = A.evaluate U := rfl

/-- The fixed-object readout states equality of the complete actual reduct. -/
theorem NaturalModel.toFixedModel_fixed (A : NaturalModel R T rank)
    (names : Subsignature S T.signature)
    (same : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixed : FixedPolynomialReduct names.val same A.val D)
    (U : Type u) [CommRing U] [Algebra R U] :
    names.val.restrict (A.toFixedModel names same D fixed U).model.obj = D.toStructure U :=
  (A.toFixedModel names same D fixed U).fixed

/-- The actual carrier identification keeps the prescribed independent fixed rank. -/
theorem NaturalModel.toFixedModel_carrier_eq (A : NaturalModel R T rank)
    (names : Subsignature S T.signature)
    (same : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixed : FixedPolynomialReduct names.val same A.val D)
    (U : Type u) [CommRing U] [Algebra R U] (s : S.SortType) :
    (A.toFixedModel names same D fixed U).model.obj.carrier (names.val.onSort s) =
      (Fin (fixedRank s) → U) :=
  (A.toFixedModel names same D fixed U).carrier_eq s

/-- Every actual fixed realization of the original model recovers all coefficient equations. -/
theorem NaturalModel.fixedPolynomialReduct_iff_exists_fixedModels
    (A : NaturalModel R T rank) (names : Subsignature S T.signature)
    (same : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank) :
    FixedPolynomialReduct names.val same A.val D ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U],
        ∃ M : FixedModel T names (D.toStructure U), M.model = A.evaluate U := by
  constructor
  · intro fixed U inst alg
    exact ⟨A.toFixedModel names same D fixed U, rfl⟩
  · intro objects
    apply (fixedPolynomialReduct_iff_actual_reduct names.val same A.val D).2
    intro U inst alg
    obtain ⟨M, underlying⟩ := objects U
    have reduct := M.fixed
    rw [underlying] at reduct
    exact reduct

/-- The original all-algebra actual reduct equalities recover the coefficient condition. -/
theorem NaturalModel.fixedPolynomialReduct_iff_actual_reduct
    (A : NaturalModel R T rank) (names : Subsignature S T.signature)
    (same : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank) :
    FixedPolynomialReduct names.val same A.val D ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U],
        names.val.restrict (A.evaluate U).obj = D.toStructure U :=
  SHIGURE.PolynomialRealizations.fixedPolynomialReduct_iff_actual_reduct names.val same A.val D

/-- API helper: an exact carrier cast acts by the inverse finite-index identification. -/
private theorem cast_fin_function {a b : ℕ} {U : Type u} (h : a = b)
    (e : (Fin a → U) = (Fin b → U)) (x : Fin a → U) (j : Fin b) :
    cast e x j = x (Fin.cast h.symm j) := by
  cases h
  rfl

variable {rankB : T.signature.SortType → ℕ}
  {A : NaturalModel R T rank} {B : NaturalModel R T rankB}

/-- Remove the actual identity-interpretation pullback from an original natural model arrow. -/
def NaturalLinearPrimitiveChange.realModelHom
    (H : NaturalLinearPrimitiveChange (Interpretation.identity T) A B)
    (U : Type u) [CommRing U] [Algebra R U] : A.evaluate U ⟶ B.evaluate U :=
  H.toModelHom U ≫ eqToHom (congrArg (fun F : Model T ⥤ Model T => F.obj (B.evaluate U))
    (Interpretation.pullback_identity T))

/-- API normal form: the actual same-theory arrow retains the original natural linear map. -/
@[simp] theorem NaturalLinearPrimitiveChange.realModelHom_apply
    (H : NaturalLinearPrimitiveChange (Interpretation.identity T) A B)
    (U : Type u) [CommRing U] [Algebra R U]
    (s : T.signature.SortType) (x : Fin (rank s) → U) :
    (H.realModelHom U).hom.onSort s x = H.val.app U s x := by
  simp only [realModelHom, Model.comp_apply, Model.eqToHom_apply,
    NaturalLinearPrimitiveChange.toModelHom_apply]
  rfl

omit [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] [IsEmpty S.Rel] [IsEmpty S.Partial] in
/-- Exact agreement with one independent fixed rank identifies both ambient shared ranks. -/
theorem sharedRankEquality (names : Subsignature S T.signature)
    (sameA : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (sameB : ∀ s, rankB (names.val.onSort s) = fixedRank s) :
    ∀ s ∈ Set.range names.val.onSort, rankB s = rank s := by
  rintro _ ⟨s, rfl⟩
  exact (sameB s).trans (sameA s).symm

/-- All-algebra semantic identity components imply the actual carrier-cast condition. -/
theorem NaturalLinearPrimitiveChange.realModelHom_fixesCarriers
    (H : NaturalLinearPrimitiveChange (Interpretation.identity T) A B)
    (names : Subsignature S T.signature)
    (sameA : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (sameB : ∀ s, rankB (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixedA : FixedPolynomialReduct names.val sameA A.val D)
    (fixedB : FixedPolynomialReduct names.val sameB B.val D)
    (fixes : fixesSharedSorts (Set.range names.val.onSort)
      (sharedRankEquality names sameA sameB) H.val)
    (U : Type u) [CommRing U] [Algebra R U] :
    FixedModel.FixesCarriers (A.toFixedModel names sameA D fixedA U)
      (B.toFixedModel names sameB D fixedB U) (H.realModelHom U) := by
  intro s x
  funext j
  rw [NaturalLinearPrimitiveChange.realModelHom_apply]
  exact (fixes U (names.val.onSort s) ⟨s, rfl⟩ x j).trans
    (cast_fin_function ((sameA s).trans (sameB s).symm) _ x j).symm

/-- The actual fixed-model Hom is constructed from independent semantic fixed-sort identity. -/
def NaturalLinearPrimitiveChange.toFixedModelHom
    (H : NaturalLinearPrimitiveChange (Interpretation.identity T) A B)
    (names : Subsignature S T.signature)
    (sameA : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (sameB : ∀ s, rankB (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixedA : FixedPolynomialReduct names.val sameA A.val D)
    (fixedB : FixedPolynomialReduct names.val sameB B.val D)
    (fixes : fixesSharedSorts (Set.range names.val.onSort)
      (sharedRankEquality names sameA sameB) H.val)
    (U : Type u) [CommRing U] [Algebra R U] :
    FixedModel.Hom (A.toFixedModel names sameA D fixedA U)
      (B.toFixedModel names sameB D fixedB U) :=
  FixedModel.Hom.mk (H.realModelHom U)
    (H.realModelHom_fixesCarriers names sameA sameB D fixedA fixedB fixes U)

/-- API normal form: forgetting the fixed Hom recovers the original actual model arrow. -/
@[simp] theorem NaturalLinearPrimitiveChange.toFixedModelHom_modelHom
    (H : NaturalLinearPrimitiveChange (Interpretation.identity T) A B)
    (names : Subsignature S T.signature)
    (sameA : ∀ s, rank (names.val.onSort s) = fixedRank s)
    (sameB : ∀ s, rankB (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixedA : FixedPolynomialReduct names.val sameA A.val D)
    (fixedB : FixedPolynomialReduct names.val sameB B.val D)
    (fixes : fixesSharedSorts (Set.range names.val.onSort)
      (sharedRankEquality names sameA sameB) H.val)
    (U : Type u) [CommRing U] [Algebra R U] :
    (H.toFixedModelHom names sameA sameB D fixedA fixedB fixes U).modelHom =
      H.realModelHom U := rfl

end SHIGURE.PolynomialRealizations
