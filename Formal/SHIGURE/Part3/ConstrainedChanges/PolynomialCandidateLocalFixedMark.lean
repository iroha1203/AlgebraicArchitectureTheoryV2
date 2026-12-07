import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialLocalFreeCharts

/-! # Original local fixed coefficients generate the actual fixed mark

The original local vertex frame determines the mark from the independently
specified fixed source. Its primitive preservation is proved from the
original fixed residual coefficients, by the actual all-algebra reduct
criterion. No native isomorphism, completed mark or preservation certificate
is supplied. The original rank equalities are retained without imposing a
same-theory or general-linear restriction on the closed named interpretation.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateLocalFixedMark
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges PolynomialNaturalMaps

/-- The prescribed rank equality transports the original vector on every
algebra, before any structure or sheaf model is inserted. -/
private def rankMap {R : Type u} [CommRing R] (m n : ℕ) (same : n = m) :
    NaturalLinearMap R (ULift.{u} (Fin m)) (ULift.{u} (Fin n)) where
  app _ _ _ := {
    toFun := fun x j => x ⟨Fin.cast same j.down⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  naturality := fun _ _ _ => rfl

/-- Its generic matrix consists of exactly the original rank-cast identity
entries, with the output and input coordinates both retained. -/
private theorem rankMap_entry {R : Type u} [CommRing R] (m n : ℕ) (same : n = m)
    (i : Fin n) (j : Fin m) :
    extractMatrix (rankMap (R := R) m n same) ⟨i⟩ ⟨j⟩ =
      if Fin.cast same i = j then 1 else 0 := by
  cases same
  change (Pi.single (ULift.up j) (1 : R) : ULift.{u} (Fin m) → R) (ULift.up i) = _
  by_cases h : i = j
  · subst j
    simp only [Pi.single_eq_same, Fin.cast_refl, id_eq, ↓reduceIte]
  · simp only [Pi.single_apply, ULift.up.injEq, h, Fin.cast_refl, id_eq, ↓reduceIte]

/-- Equality casts of original structure objects have the ordinary carrier
cast as their point action; the equality itself is kept abstract. -/
private theorem structureCast {K : Signature.{u}} {A B : Structure K}
    (same : A = B) (s : K.SortType) (x : A.carrier s) :
    (eqToHom same : A ⟶ B).onSort s x = cast (congrArg (fun C : Structure K => C.carrier s) same) x := by
  cases same
  rfl

/-- The dependent carrier equality is read using the original numerical
rank equality, without inspecting the proof of the structure equality. -/
private theorem castVector {U : Type u} {m n : ℕ} (same : m = n)
    (carriers : (Fin m → U) = (Fin n → U)) (x : Fin m → U) (j : Fin n) :
    cast carriers x j = x (Fin.cast same.symm j) := by
  cases same
  rfl

variable {R : Type u} [CommRing R] {K : Signature.{u}} {T : Theory.{u}}
  [IsEmpty K.Rel] [IsEmpty K.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (names : Subsignature K T.signature)
  (rank : T.signature.SortType → ℕ) (ρ : K.SortType → ℕ)
  (ranks : ∀ s, rank (names.val.onSort s) = ρ s)

/-- The original empty relation vocabulary supplies the literal empty-Law
source dictionary; this adds no assumption on the fixed source. -/
local instance fixedSourceRelEmpty : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- The original empty partial vocabulary supplies the same dictionary for
the literal empty-Law source theory. -/
local instance fixedSourcePartialEmpty : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- The native carrier family of the original fixed inclusion uses exactly
the specified finite-index transports. -/
private def rankFamily : NaturalLinearStateFamily R names.val.onSort ρ rank :=
  fun s => rankMap (ρ s) (rank (names.val.onSort s)) (ranks s)

/-- The original fixed residuals construct a primitive-preserving map from
the prescribed fixed model on every algebra. The actual model arrow is
created from the full reduct equality and its carrier action is read back. -/
private theorem rankFamily_preserves
    (F : NaturalModel R K.emptyTheory ρ) (A : NaturalModel R T rank)
    (fixed : FixedPolynomialReduct names.val ranks A.val F.val) :
    LinearPreservesAll (names.val.toInterpretation (T := T)) F A
      (rankFamily (R := R) (K := K) (T := T) names rank ρ ranks) := by
  intro U inst alg
  have reduct := (fixedPolynomialReduct_iff_actual_reduct
    (R := R) (S := K) (T := T.signature) (rank := rank) (fixedRank := ρ)
    names.val ranks A.val F.val).1 fixed U
  have objects :
      (((names.val.toInterpretation (T := T)).pullback.obj (A.evaluate U)).obj) =
        (F.evaluate U).obj :=
    (names.val.toInterpretation_pullback_obj_restrict (A.evaluate U)).trans reduct
  let h : F.evaluate U ⟶ (names.val.toInterpretation (T := T)).pullback.obj (A.evaluate U) :=
    ObjectProperty.homMk (eqToHom objects.symm)
  apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
  refine ⟨h, ?_⟩
  intro s x
  change (eqToHom objects.symm : (F.evaluate U).obj ⟶
    ((names.val.toInterpretation (T := T)).pullback.obj (A.evaluate U)).obj).onSort s x = _
  rw [structureCast]
  funext j
  exact castVector (ranks s).symm _ x j

variable (dF : PrimitiveDegreeBounds K) (dA : PrimitiveDegreeBounds T.signature)
  (F : SheafPolynomialModel (Spec (.of R)) K.emptyTheory ρ dF.toSheaf)
  (A : SheafPolynomialModel (Spec (.of R)) T rank dA.toSheaf)
  (fixedFrame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s) ≅ F.str.carrier s)
  (vertexFrame : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank t) ≅ A.str.carrier t)

/-- The original vertex frame and the original fixed source frame determine
each actual mark. No primitive-preserving isomorphism is selected as input. -/
def carrier
    (E : K.SortType → (Spec (.of R)).Modules)
    (B : T.signature.SortType → (Spec (.of R)).Modules)
    (fixedFrame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s) ≅ E s)
    (vertexFrame : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank t) ≅ B t)
    (s : K.SortType) : E s ≅ B (names.val.onSort s) :=
  (fixedFrame s).symm ≪≫
    (eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))) (ranks s))).symm ≪≫
      vertexFrame (names.val.onSort s)

/-- The original sheaf rank cast has the same rectangular identity entries
as its prescribed finite-index action. -/
private theorem sheafRankCast_entry {X : Scheme.{u}} (m n : ℕ) (same : n = m)
    (i : Fin n) (j : Fin m) :
    freeSheafLinearMapMatrixEquiv X m n
      (eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf X) same)).inv i j =
        if Fin.cast same i = j then 1 else 0 := by
  cases same
  rw [eqToIso_refl, Iso.refl_inv]
  have identityMatrix :
      freeSheafLinearMapMatrixEquiv X m m
        (𝟙 (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m)))) = 1 :=
    freeSheafLinearMapMatrix_id X m
  change freeSheafLinearMapMatrixEquiv X m m
    (𝟙 (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m)))) i j = _
  rw [identityMatrix]
  simp only [Fin.cast_refl, id_eq, Matrix.one_apply]

/-- Reading the actual generated carrier mark gives the original native
rank family, at every sort and every coefficient algebra. -/
private theorem carrier_reads :
    specFreeChartCarrierNaturalsEquiv ρ rank F.str.carrier A.str.carrier
      fixedFrame vertexFrame names.val.onSort
      (fun s => (carrier (R := R) (K := K) (T := T) names rank ρ ranks F.str.carrier A.str.carrier fixedFrame vertexFrame s).hom) =
        rankFamily (R := R) (K := K) (T := T) names rank ρ ranks := by
  apply NaturalLinearStateFamily.matrices_injective
  funext s i j
  change ((StateMatrices.ringEquiv (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
      names.val.onSort ρ rank
      (freeChartCarrierMatricesEquiv ρ rank F.str.carrier A.str.carrier fixedFrame vertexFrame names.val.onSort
        (fun s => (carrier (R := R) (K := K) (T := T) names rank ρ ranks F.str.carrier A.str.carrier fixedFrame vertexFrame s).hom))).toNatural).matrices s i j = _
  rw [StateMatrices.matrices_toNatural]
  change (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
      (freeChartLinearMapMatrixEquiv (fixedFrame s) (vertexFrame (names.val.onSort s))
        (carrier (R := R) (K := K) (T := T) names rank ρ ranks F.str.carrier A.str.carrier fixedFrame vertexFrame s).hom i j) = _
  have raw : (fixedFrame s).hom ≫
      (carrier (R := R) (K := K) (T := T) names rank ρ ranks F.str.carrier A.str.carrier fixedFrame vertexFrame s).hom ≫
        (vertexFrame (names.val.onSort s)).inv =
      (eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))) (ranks s))).inv := by
    simp only [carrier, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [freeChartLinearMapMatrixEquiv_apply, raw,
    sheafRankCast_entry (ρ s) (rank (names.val.onSort s)) (ranks s) i j]
  change _ = extractMatrix (rankMap (R := R) (ρ s) (rank (names.val.onSort s)) (ranks s)) ⟨i⟩ ⟨j⟩
  rw [rankMap_entry]
  split_ifs <;> simp only [map_one, map_zero]

/-- The original local fixed residual coefficients generate the whole
actual endpoint mark, including every primitive graph on every test scheme. -/
def endpoint
    (fixed : FixedPolynomialReduct names.val ranks
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) dA A vertexFrame).val
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame).val) :
    SheafPolynomialEndpointIso (names.val.toInterpretation (T := T)) F A where
  onSort := carrier (R := R) (K := K) (T := T) names rank ρ ranks F.str.carrier A.str.carrier fixedFrame vertexFrame
  preserves := by
    apply (specFreeChart_preserves_iff (R := R) (S := K.emptyTheory) (T := T)
      (m := ρ) (n := rank) dF dA F A fixedFrame vertexFrame
      (names.val.toInterpretation (T := T)) _).2
    change LinearPreservesAll (names.val.toInterpretation (T := T))
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) dA A vertexFrame)
      (specFreeChartCarrierNaturalsEquiv ρ rank F.str.carrier A.str.carrier
        fixedFrame vertexFrame names.val.onSort
        (fun s => (carrier (R := R) (K := K) (T := T) names rank ρ ranks
          F.str.carrier A.str.carrier fixedFrame vertexFrame s).hom))
    rw [carrier_reads (R := R) (K := K) (T := T) names rank ρ ranks dF dA F A fixedFrame vertexFrame]
    exact rankFamily_preserves (R := R) (K := K) (T := T) names rank ρ ranks
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) dA A vertexFrame) fixed

/-- The generated original mark is the same original rank-cast frame map;
its primitive proof changes neither the point action nor its inverse. -/
theorem endpoint_carrier
    (fixed : FixedPolynomialReduct names.val ranks
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) dA A vertexFrame).val
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame).val)
    (s : K.SortType) :
    (endpoint (R := R) (K := K) (T := T) names rank ρ ranks dF dA F A fixedFrame vertexFrame fixed).onSort s =
      (fixedFrame s).symm ≪≫
        (eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))) (ranks s))).symm ≪≫
          vertexFrame (names.val.onSort s) := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateLocalFixedMark
