import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTestNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport

/-! # Actual models and their independent free-chart models

The actual framed test structures are isomorphic to the independently
extracted natural structures. Original polynomial equations on arbitrary
test schemes are recovered by affine restriction and module-point separation.

## Implementation notes

The whole primitive equivalence is reused before transporting Laws. The
inverse uses the original term evaluator on every affine chart of each test;
it does not take all-test satisfaction as an extra certificate.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X : Scheme.{u}} [IsAffine X] {sig : Signature.{u}}
  (rank : sig.SortType → ℕ)

/-- The extracted primitive evaluates on the coordinates of the original actual typed assignment. -/
theorem freeChartPrimitiveEquiv_assignment
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    (Γ : List sig.SortType) (t : sig.SortType) (d : ℕ)
    (η : {η : SheafNaturalMap (polynomialInputModule E Γ) (E t) // HasSheafDegreeLE _ _ d η})
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S]
    (xs : Assignment (fun s => ModulePoint (E s)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) Γ) (j : Fin (rank t)) :
    freeChartCarrierPointEquiv rank E frame S t
        (η.val.app (Spec (.of S)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)
          ((polynomialInputPointEquiv E Γ
            (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).symm xs)) j =
      (freeChartPrimitiveEquiv rank E frame Γ t d η).val.app S
        (assignmentCoordinatesEquiv rank S Γ
          (xs.map (fun s => freeChartCarrierPointEquiv rank E frame S s))) ⟨j⟩ := by
  have h := freeChartOperationEquiv_app (polynomialInputModule E Γ) (E t)
    (polynomialInputModule_finiteLocallyFree E Γ
      (fun s => (freeChartCarrier_rank rank E frame s).1))
    (freeChartCarrier_rank rank E frame t).1
    (freeChartInputBasis rank E frame Γ) (freeChartCarrierBasis rank E frame t) d η S
    (freeChartAssignmentPointEquiv rank E frame Γ S xs)
  have result :
      freeChartCarrierPointEquiv rank E frame S t
          (η.val.app (Spec (.of S)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)
            ((polynomialInputPointEquiv E Γ
              (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).symm xs)) j =
        (freeChartPrimitiveEquiv rank E frame Γ t d η).val.app S
          (freeChartAssignmentPointEquiv rank E frame Γ S xs) ⟨j⟩ := by
    simpa only [sheafAffineCoordinateApp, freeChartAssignmentPointEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply] using (congrFun h ⟨j⟩).symm
  rw [freeChartAssignmentPointEquiv_apply] at result
  exact result

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- Actual free-frame coordinates preserve both original primitive families on every chart-algebra test. -/
def SheafPolynomialStructure.freeChartTestStructureMap (A : SheafPolynomialStructure X sig)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s)
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S] :
    StructureMap (A.toStructure (Spec (.of S))
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S))
      ((A.toChartNaturalStructure rank d bounded frame).toStructure S) where
  onSort s := freeChartCarrierPointEquiv rank A.carrier frame S s
  total_comm f xs := by
    funext j
    exact freeChartPrimitiveEquiv_assignment rank A.carrier frame
      (sig.totalArity f).inputs (sig.totalArity f).output (d.total f)
      ⟨A.total f, bounded.1 f⟩ S xs j
  quantity_comm q xs := by
    funext j
    exact freeChartPrimitiveEquiv_assignment rank A.carrier frame
      (sig.quantityArity q).inputs (sig.quantityArity q).output (d.quantity q)
      ⟨A.quantity q, bounded.2 q⟩ S xs j
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- The original actual test structure and independent chart structure are genuinely isomorphic. -/
def SheafPolynomialStructure.freeChartTestStructureIso (A : SheafPolynomialStructure X sig)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s)
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S] :
    A.toStructure (Spec (.of S)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S) ≅
      (A.toChartNaturalStructure rank d bounded frame).toStructure S :=
  (A.freeChartTestStructureMap rank d bounded frame S).iso_of_bijective_reflects
    (fun s => (freeChartCarrierPointEquiv rank A.carrier frame S s).bijective)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)

/-- The whole test isomorphism uses the original actual frame point coordinates. -/
@[simp] theorem SheafPolynomialStructure.freeChartTestStructureIso_onSort
    (A : SheafPolynomialStructure X sig)
    (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s)
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S]
    (s : sig.SortType) (x : ModulePoint (A.carrier s)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) :
    (A.freeChartTestStructureIso rank d bounded frame S).hom.onSort s x =
      freeChartCarrierPointEquiv rank A.carrier frame S s x := rfl

/-- Every actual all-test model supplies the independent chart model with all its original Laws. -/
def SheafPolynomialModel.toChartNaturalModel {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s) :
    NaturalModel (X.presheaf.obj (op ⊤)) T rank :=
  ⟨A.str.toChartNaturalStructure rank d A.bounded frame, fun S _ _ i =>
    Structure.law_holds_of_iso (A.str.freeChartTestStructureIso rank d A.bounded frame S)
      (A.holds (Spec (.of S)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S) i)⟩

/-- Extraction reads the original primitive structure without unfolding any transported Law proof. -/
theorem SheafPolynomialModel.toChartNaturalModel_val {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s) :
    (SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := rank) d A frame).val =
      SheafPolynomialStructure.toChartNaturalStructure rank A.str d A.bounded frame := rfl

/-- Actual model extraction retains all numerical primitive degree bounds. -/
theorem SheafPolynomialModel.toChartNaturalModel_bounded {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s) :
    NaturalStructure.HasDegreeBounds (sig := T.signature) (rank := rank)
      (R := X.presheaf.obj (op ⊤)) d
      (SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := rank) d A frame).val := by
  rw [SheafPolynomialModel.toChartNaturalModel_val (X := X) (T := T) (rank := rank) d A frame]
  exact SheafPolynomialStructure.toChartNaturalStructure_bounded rank A.str d A.bounded frame

/-- Affine charts of each original test recover an unconditional equation from all chart-algebra tests. -/
theorem SheafPolynomialStructure.equation_holds_of_chartAlgebras
    (A : SheafPolynomialStructure X sig) (e : ActualPolynomialEquation sig)
    (chartLaw : ∀ (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S],
      e.toLaw.Holds (A.toStructure (Spec (.of S))
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S))) :
    ∀ (T : Scheme.{u}) (g : T ⟶ X), e.toLaw.Holds (A.toStructure T g) := by
  intro T g
  apply (Law.holds_equality_totalValue_iff e.left e.right (A.toStructure T g)).2
  intro xs
  apply modulePoint_eq_of_affine_pullbacks g (A.carrier e.result)
  intro V
  rw [A.term_totalValue_test_naturality g V.property.fromSpec e.left xs,
    A.term_totalValue_test_naturality g V.property.fromSpec e.right xs]
  let inside : V.1 ≤ g ⁻¹ᵁ (⊤ : X.Opens) := by simp
  letI : Algebra (X.presheaf.obj (op ⊤)) (T.presheaf.obj (op V.1)) :=
    (g.appLE ⊤ V.1 inside).hom.toAlgebra
  have test : sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩
      (T.presheaf.obj (op V.1)) = V.property.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top X) V.property inside
  have h := chartLaw (T.presheaf.obj (op V.1))
  rw [test] at h
  exact (Law.holds_equality_totalValue_iff e.left e.right _).1 h _

/-- The all-test equation is equivalent to the original equation on every algebra of the chart. -/
theorem SheafPolynomialStructure.equation_holds_iff_chartAlgebras
    (A : SheafPolynomialStructure X sig) (e : ActualPolynomialEquation sig) :
    (∀ (T : Scheme.{u}) (g : T ⟶ X), e.toLaw.Holds (A.toStructure T g)) ↔
      ∀ (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S],
        e.toLaw.Holds (A.toStructure (Spec (.of S))
          (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) := by
  constructor
  · intro h S _ _
    exact h _ _
  · exact A.equation_holds_of_chartAlgebras e

/-- Independent bounded equation models generate actual all-test equation models on the original framed carriers. -/
def NaturalModel.toSheafOnCarriers {I : Type u} (equations : I → ActualPolynomialEquation sig)
    (A : NaturalModel (X.presheaf.obj (op ⊤)) (equationTheory equations) rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.val.HasDegreeBounds d)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) :
    SheafPolynomialModel X (equationTheory equations) rank d.toSheaf where
  str := A.val.toSheafOnCarriers rank d bounded E frame
  carrierRank := freeChartCarrier_rank rank E frame
  bounded := A.val.toSheafOnCarriers_bounded rank d bounded E frame
  holds T g i := by
    let B := A.val.toSheafOnCarriers rank d bounded E frame
    have hB := A.val.toSheafOnCarriers_bounded rank d bounded E frame
    apply B.equation_holds_of_chartAlgebras (equations i) _ T g
    intro S _ _
    have chart : (equations i).toLaw.Holds
        ((B.toChartNaturalStructure rank d hB frame).toStructure S) := by
      rw [NaturalStructure.freeChart_roundtrip]
      exact A.property S i
    exact Structure.law_holds_of_iso
      (B.freeChartTestStructureIso rank d hB frame S).symm chart

/-- Construction reads exactly the original whole primitive inverse, independently of the all-test Law proof. -/
theorem NaturalModel.toSheafOnCarriers_str {I : Type u}
    (equations : I → ActualPolynomialEquation sig)
    (A : NaturalModel (X.presheaf.obj (op ⊤)) (equationTheory equations) rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.val.HasDegreeBounds d)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) :
    (NaturalModel.toSheafOnCarriers rank equations A d bounded E frame).str =
      NaturalStructure.toSheafOnCarriers rank A.val d bounded E frame := rfl

/-- Extracting the constructed actual model recovers the entire independent natural model and every original Law. -/
theorem NaturalModel.freeChart_roundtrip {I : Type u} (equations : I → ActualPolynomialEquation sig)
    (A : NaturalModel (X.presheaf.obj (op ⊤)) (equationTheory equations) rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.val.HasDegreeBounds d)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) :
    SheafPolynomialModel.toChartNaturalModel (X := X) (T := equationTheory equations) (rank := rank) d
      (NaturalModel.toSheafOnCarriers rank equations A d bounded E frame) frame = A := by
  apply Subtype.ext
  rw [SheafPolynomialModel.toChartNaturalModel_val (X := X) (T := equationTheory equations) (rank := rank) d
    (NaturalModel.toSheafOnCarriers rank equations A d bounded E frame) frame]
  simp only [NaturalModel.toSheafOnCarriers_str]
  exact NaturalStructure.freeChart_roundtrip rank A.val d bounded E frame

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- Equal bounded structures have equal whole primitive inverses, with both degree witnesses transported together. -/
private theorem freeChartInverse_congr (d : PrimitiveDegreeBounds sig)
    (N M : NaturalStructure (X.presheaf.obj (op ⊤)) sig rank)
    (hN : N.HasDegreeBounds d) (hM : M.HasDegreeBounds d) (same : N = M)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s) :
    NaturalStructure.toSheafOnCarriers rank N d hN E frame =
      NaturalStructure.toSheafOnCarriers rank M d hM E frame := by
  cases same
  rfl

/-- Reconstructing the extracted model retains the whole original actual structure on all test schemes. -/
theorem SheafPolynomialModel.freeChart_roundtrip {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (d : PrimitiveDegreeBounds sig)
    (A : SheafPolynomialModel X (equationTheory equations) rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s) :
    (SheafPolynomialModel.toChartNaturalModel (X := X) (T := equationTheory equations) (rank := rank)
      d A frame).toSheafOnCarriers rank equations d
      (by
        rw [SheafPolynomialModel.toChartNaturalModel_val (X := X) (T := equationTheory equations)
          (rank := rank) d A frame]
        exact SheafPolynomialStructure.toChartNaturalStructure_bounded rank A.str d A.bounded frame)
      A.str.carrier frame = A := by
  apply SheafPolynomialModel.ext
  rw [NaturalModel.toSheafOnCarriers_str]
  have extractedBound : NaturalStructure.HasDegreeBounds (sig := sig) (rank := rank)
      (R := X.presheaf.obj (op ⊤)) d
      (SheafPolynomialModel.toChartNaturalModel (X := X) (T := equationTheory equations) (rank := rank)
        d A frame).val := by
    rw [SheafPolynomialModel.toChartNaturalModel_val (X := X) (T := equationTheory equations)
      (rank := rank) d A frame]
    exact SheafPolynomialStructure.toChartNaturalStructure_bounded rank A.str d A.bounded frame
  have transported := freeChartInverse_congr rank d
    (SheafPolynomialModel.toChartNaturalModel (X := X) (T := equationTheory equations)
      (rank := rank) d A frame).val
    (SheafPolynomialStructure.toChartNaturalStructure rank A.str d A.bounded frame)
    extractedBound
    (SheafPolynomialStructure.toChartNaturalStructure_bounded rank A.str d A.bounded frame)
    (SheafPolynomialModel.toChartNaturalModel_val (X := X) (T := equationTheory equations)
      (rank := rank) d A frame) A.str.carrier frame
  exact transported.trans
    (SheafPolynomialStructure.freeChart_roundtrip rank A.str d A.bounded frame)

section Spectrum

variable {R : Type u} [CommRing R]

/-- The actual spectrum chart model is transported through the existing global-sections ring isomorphism. -/
def SheafPolynomialModel.toSpecNaturalModel {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    NaturalModel R T rank :=
  (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := T) (rank := rank) d A frame).baseChange
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom

/-- The normalized whole model is the existing scalar transport of the independently extracted chart model. -/
theorem SheafPolynomialModel.toSpecNaturalModel_eq_baseChange {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A frame =
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := T) (rank := rank)
        d A frame).baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom := rfl

/-- Scalar-normalized extraction reads the existing independent primitive base change without expanding Laws. -/
theorem SheafPolynomialModel.toSpecNaturalModel_val {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A frame).val =
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := T) (rank := rank)
        d A frame).val.baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom := by
  exact (congrArg (fun N : NaturalModel R T rank => N.val)
    (SheafPolynomialModel.toSpecNaturalModel_eq_baseChange (R := R) (T := T) (rank := rank)
      d A frame)).trans
    (NaturalModel.baseChange_val
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := T) (rank := rank)
        d A frame) (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom)

/-- Transport through the actual global-sections ring isomorphism preserves the original numerical degree bounds. -/
theorem SheafPolynomialModel.toSpecNaturalModel_bounded {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    NaturalStructure.HasDegreeBounds (sig := T.signature) (rank := rank) (R := R) d
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A frame).val := by
  rw [SheafPolynomialModel.toSpecNaturalModel_val (R := R) (T := T) (rank := rank) d A frame]
  exact NaturalStructure.HasDegreeBounds.baseChange d
    (SheafPolynomialModel.toChartNaturalModel_bounded (X := Spec (.of R)) (T := T) (rank := rank)
      d A frame)
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom

/-- An independent model over the original ring generates the actual framed model using inverse scalar transport. -/
def NaturalModel.toSpecSheafOnCarriers {I : Type u} (equations : I → ActualPolynomialEquation sig)
    (A : NaturalModel R (equationTheory equations) rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.val.HasDegreeBounds d)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s) :
    SheafPolynomialModel (Spec (.of R)) (equationTheory equations) rank d.toSheaf :=
  NaturalModel.toSheafOnCarriers (X := Spec (.of R)) rank equations
    (A.baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom) d
    (NaturalStructure.HasDegreeBounds.baseChange d bounded
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom) E frame

/-- The scalar-normalized model reads exactly the original primitive inverse after inverse ring transport. -/
theorem NaturalModel.toSpecSheafOnCarriers_str {I : Type u}
    (equations : I → ActualPolynomialEquation sig)
    (A : NaturalModel R (equationTheory equations) rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.val.HasDegreeBounds d)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s) :
    (NaturalModel.toSpecSheafOnCarriers rank equations A d bounded E frame).str =
      NaturalStructure.toSheafOnCarriers rank
        (A.baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom).val d
        (NaturalStructure.HasDegreeBounds.baseChange d bounded
          (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom) E frame := rfl

/-- Extracting the actual spectrum model recovers the entire independent model over its original coefficient ring. -/
theorem NaturalModel.specFreeChart_roundtrip {I : Type u}
    (equations : I → ActualPolynomialEquation sig)
    (A : NaturalModel R (equationTheory equations) rank)
    (d : PrimitiveDegreeBounds sig) (bounded : A.val.HasDegreeBounds d)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s) :
    SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d
      (NaturalModel.toSpecSheafOnCarriers rank equations A d bounded E frame) frame = A := by
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have chartRound := NaturalModel.freeChart_roundtrip (X := Spec (.of R)) rank equations
    (A.baseChange e.symm.toRingHom) d
    (NaturalStructure.HasDegreeBounds.baseChange d bounded e.symm.toRingHom) E frame
  have scalarRound : (A.baseChange e.symm.toRingHom).baseChange e.toRingHom = A := by
    rw [NaturalModel.baseChange_comp, RingEquiv.toRingHom_comp_symm_toRingHom, NaturalModel.baseChange_id]
  exact (congrArg (fun N => NaturalModel.baseChange N e.toRingHom) chartRound).trans scalarRound

/-- The normalized independent model and its inverse scalar transport recover the original chart model as a whole. -/
private theorem specNaturalModel_inverseTransport {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (d : PrimitiveDegreeBounds sig)
    (A : SheafPolynomialModel (Spec (.of R)) (equationTheory equations) rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank)
      d A frame).baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom =
      SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := equationTheory equations)
        (rank := rank) d A frame := by
  unfold SheafPolynomialModel.toSpecNaturalModel
  rw [NaturalModel.baseChange_comp, RingEquiv.symm_toRingHom_comp_toRingHom, NaturalModel.baseChange_id]

/-- Reconstructing after scalar-normalized extraction retains the whole actual spectrum model on every test scheme. -/
theorem SheafPolynomialModel.specFreeChart_roundtrip {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (d : PrimitiveDegreeBounds sig)
    (A : SheafPolynomialModel (Spec (.of R)) (equationTheory equations) rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    NaturalModel.toSpecSheafOnCarriers rank equations
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank)
        d A frame) d
      (SheafPolynomialModel.toSpecNaturalModel_bounded (R := R) (T := equationTheory equations)
        (rank := rank) d A frame) A.str.carrier frame = A := by
  apply SheafPolynomialModel.ext
  rw [NaturalModel.toSpecSheafOnCarriers_str]
  have values := (congrArg Subtype.val (specNaturalModel_inverseTransport rank equations d A frame)).trans
    (SheafPolynomialModel.toChartNaturalModel_val (X := Spec (.of R)) (T := equationTheory equations)
      (rank := rank) d A frame)
  have transported := freeChartInverse_congr (X := Spec (.of R)) rank d
    ((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank)
      d A frame).baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom).val
    (SheafPolynomialStructure.toChartNaturalStructure rank A.str d A.bounded frame)
    (NaturalStructure.HasDegreeBounds.baseChange d
      (SheafPolynomialModel.toSpecNaturalModel_bounded (R := R) (T := equationTheory equations)
        (rank := rank) d A frame)
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom)
    (SheafPolynomialStructure.toChartNaturalStructure_bounded rank A.str d A.bounded frame)
    values A.str.carrier frame
  exact transported.trans
    (SheafPolynomialStructure.freeChart_roundtrip rank A.str d A.bounded frame)

end Spectrum

end SHIGURE.PolynomialRealizations
