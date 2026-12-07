import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialLocalFreeCharts

/-! # The prescribed fixed data itself as the actual fixed sheaf source

For each independent fixed natural structure, generic polynomial degrees
supply the necessary bounds. The existing primitive chart inverse builds
its actual standard free sheaf structure, and the empty required Law is
discharged directly. Primitive extraction and inverse scalar transport
recover exactly the original fixed data, not a reduct defined from the
new vertex model.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateOriginalFixed
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations

variable {R : Type u} [CommRing R] {K : Signature.{u}} {ρ : K.SortType → ℕ}
  (F : NaturalStructure R K ρ)

/-- Each primitive is bounded by the maximum generic polynomial degree of
its finitely many original output coordinates, including rank zero. -/
def degree : PrimitiveDegreeBounds K where
  total f := Finset.univ.sup
    (fun j : Fin (ρ (K.totalArity f).output) => ((F.coefficients.total f j).totalDegree : ℕ))
  quantity q := Finset.univ.sup
    (fun j : Fin (ρ (K.quantityArity q).output) => ((F.coefficients.quantity q j).totalDegree : ℕ))

/-- These generated bounds hold for the original generic polynomials. -/
theorem bounded : F.HasDegreeBounds (degree F) := by
  constructor
  · intro f j
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    exact Finset.le_sup
      (s := (Finset.univ : Finset (Fin (ρ (K.totalArity f).output))))
      (f := fun j : Fin (ρ (K.totalArity f).output) => ((F.coefficients.total f j).totalDegree : ℕ))
      (Finset.mem_univ j)
  · intro q j
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    exact Finset.le_sup
      (s := (Finset.univ : Finset (Fin (ρ (K.quantityArity q).output))))
      (f := fun j : Fin (ρ (K.quantityArity q).output) => ((F.coefficients.quantity q j).totalDegree : ℕ))
      (Finset.mem_univ j)

/-- The existing inverse spectrum scalar map transports the prescribed
fixed primitive data before the ordinary primitive chart inverse is used. -/
private def scalarBackward : NaturalStructure Γ(Spec (.of R), ⊤) K ρ :=
  F.baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom

/-- Original numerical degrees survive this existing scalar transport. -/
private theorem scalarBackward_bounded :
    (scalarBackward F).HasDegreeBounds (degree F) :=
  NaturalStructure.HasDegreeBounds.baseChange (degree F) (bounded F)
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom

/-- Forward scalar normalization cancels the inverse transport on the whole
independent fixed structure, over arbitrary commutative rings. -/
private theorem scalarBackward_roundtrip :
    (scalarBackward F).baseChange
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom = F := by
  rw [scalarBackward, NaturalStructure.baseChange_comp,
    RingEquiv.toRingHom_comp_symm_toRingHom, NaturalStructure.baseChange_id]

variable [IsEmpty K.Rel] [IsEmpty K.Partial]

/-- The original relation emptiness supplies the literal empty-Law theory
instance without an additional assumption. -/
local instance fixedSourceRelEmpty : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- The original partial emptiness supplies the same empty-Law source
instance without changing the specified fixed vocabulary. -/
local instance fixedSourcePartialEmpty : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- This lawful native model retains the independently prescribed fixed
primitives. Its only required Laws are the original empty family. -/
def model : NaturalModel R K.emptyTheory ρ :=
  ⟨F, by intro U inst alg l; exact PEmpty.elim l⟩

/-- The existing primitive inverse realizes the fixed structure on its
prescribed standard free carriers; all empty source Laws are proved directly. -/
def sheafModel : SheafPolynomialModel (Spec (.of R)) K.emptyTheory ρ (degree F).toSheaf where
  str := NaturalStructure.toSheafOnCarriers (X := Spec (.of R)) (sig := K) ρ
    (scalarBackward F) (degree F) (scalarBackward_bounded F)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s))
    (fun _ => Iso.refl _)
  carrierRank := freeChartCarrier_rank ρ
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s))
    (fun _ => Iso.refl _)
  bounded := NaturalStructure.toSheafOnCarriers_bounded (X := Spec (.of R)) (sig := K) ρ
    (scalarBackward F) (degree F) (scalarBackward_bounded F)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s))
    (fun _ => Iso.refl _)
  holds := by intro Y g l; exact PEmpty.elim l

/-- Every original fixed carrier has its literal standard free frame. -/
def frame (s : K.SortType) :
    RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s) ≅
      (sheafModel F).str.carrier s := Iso.refl _

/-- Primitive chart extraction and the existing spectrum normalization
recover the whole prescribed fixed structure, including every primitive. -/
theorem chart_structure :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ)
      (degree F) (sheafModel F) (frame F)).val = F := by
  rw [SheafPolynomialModel.toSpecNaturalModel_val,
    SheafPolynomialModel.toChartNaturalModel_val]
  have original := NaturalStructure.freeChart_roundtrip (X := Spec (.of R)) (sig := K) ρ
    (scalarBackward F) (degree F) (scalarBackward_bounded F)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (ρ s))
    (fun _ => Iso.refl _)
  exact (congrArg
    (fun Q : NaturalStructure Γ(Spec (.of R), ⊤) K ρ =>
      Q.baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom)
    original).trans (scalarBackward_roundtrip F)

/-- The same whole fixed native model is recovered, with no new Law or
preservation witness chosen in the fixed-source construction. -/
theorem chart_model :
    SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ)
      (degree F) (sheafModel F) (frame F) = model F := by
  apply Subtype.ext
  exact chart_structure F

end SHIGURE.ConstrainedChanges.PolynomialCandidateOriginalFixed
