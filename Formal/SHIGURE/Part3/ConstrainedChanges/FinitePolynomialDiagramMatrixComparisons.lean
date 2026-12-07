import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramComparisons

/-! # All GL comparisons and the whole candidate groupoid

Definition 8.5's candidate comparisons consist of one arbitrary GL family per
vertex and the original simultaneous primitive, edge, fixed and parameter
equations. Both endpoints have literal identity GL on the declared shared
fixed sorts, independently of optional fixed blocks. Matrix extension and native inverse-family extraction give both
inverses on every Hom. CAN-0's whole object correspondence therefore extends
to an equivalence of the original complete groupoids.

## Implementation notes

The matrix conditions are explicit equations, not membership in the image of
a semantic comparison. Composition and inverses are constructed through the
proved Hom correspondence; their entries are the original products and
inverse matrices by the existing matrix classification.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k}

/-- All vertex GL matrices satisfying the original simultaneous comparison
equations; no generation or native-comparison witness is a field. -/
structure WholeDiagramMatrixComparison (D E : SemanticDiagram P R) where
  matrices : P.ComparisonMatrices R
  shared_source : ∀ e s, s ∈ P.sharedSorts e → matrices e.1 s = 1
  shared_target : ∀ e s, s ∈ P.sharedSorts e →
    matrices e.2.1 ((P.interpretation e).onSort s) = 1
  total_comm (v : P.shape.Vertex) (S : Type u) [CommRing S] [Algebra R S]
      (f : (P.signature v).Total)
      (xs : Assignment (fun s => Fin (P.rank v s) → S)
        ((P.signature v).totalArity f).inputs) :
    (matrices v).natural.app S _ (((D.models v).evaluate S).obj.total f xs) =
      ((E.models v).evaluate S).obj.total f (xs.map ((matrices v).natural.app S))
  quantity_comm (v : P.shape.Vertex) (S : Type u) [CommRing S] [Algebra R S]
      (q : (P.signature v).Quantity)
      (xs : Assignment (fun s => Fin (P.rank v s) → S)
        ((P.signature v).quantityArity q).inputs) :
    (matrices v).natural.app S _ (((D.models v).evaluate S).obj.quantity q xs) =
      ((E.models v).evaluate S).obj.quantity q (xs.map ((matrices v).natural.app S))
  fixed (f : P.FixedBlock) (S : Type u) [CommRing S] [Algebra R S]
      (s : (P.fixedSignature f).SortType)
      (x : Fin (P.rank (P.fixedVertex f) ((P.fixedNames f).val.onSort s)) → S) :
    (matrices (P.fixedVertex f)).natural.app S ((P.fixedNames f).val.onSort s) x = x
  square (e : P.shape.Edge) (S : Type u) [CommRing S] [Algebra R S]
      (s : (P.signature e.1).SortType) (x : Fin (P.rank e.1 s) → S) :
    (E.edge e).val.app S s ((matrices e.1).natural.app S s x) =
      (matrices e.2.1).natural.app S ((P.interpretation e).onSort s)
        ((D.edge e).val.app S s x)
  parameter (p : P.Parameter) (S : Type u) [CommRing S] [Algebra R S] :
    (matrices (P.parameterVertex p)).natural.app S (P.parameterSort p)
      (fun j => algebraMap R S (D.parameters p j)) =
        (fun j => algebraMap R S (E.parameters p j))

namespace WholeDiagramMatrixComparison

variable {D E F : SemanticDiagram P R}

/-- Full matrix entries determine a comparison; all other fields are the
original comparison equations. -/
@[ext] theorem ext {a b : WholeDiagramMatrixComparison D E}
    (h : a.matrices = b.matrices) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Extend every original GL simultaneously to an independent native
comparison using the existing all-algebra inverse-family construction. -/
def toNative (a : WholeDiagramMatrixComparison D E) : WholeDiagramComparison D E where
  vertexIso v := {
    toNaturalLinearStateIso := (a.matrices v).toNaturalIso
    total_comm := a.total_comm v
    quantity_comm := a.quantity_comm v }
  shared_source e s hs S _ _ x :=
    PolynomialBasisFamily.natural_app_eq_self _ _ (a.shared_source e s hs) S x
  shared_target e s hs S _ _ x :=
    PolynomialBasisFamily.natural_app_eq_self _ _ (a.shared_target e s hs) S x
  fixed := a.fixed
  square := a.square
  parameter := a.parameter

/-- Generic extraction reads every matrix of the original native comparison. -/
def ofNative (a : WholeDiagramComparison D E) : WholeDiagramMatrixComparison D E where
  matrices := a.matrices
  shared_source e s hs :=
    (a.vertexIso e.1).toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq s
      (a.shared_source e s hs)
  shared_target e s hs :=
    (a.vertexIso e.2.1).toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq _
      (a.shared_target e s hs)
  total_comm v S _ _ f xs := by
    rw [a.matrices_natural v]
    exact (a.vertexIso v).total_comm S f xs
  quantity_comm v S _ _ q xs := by
    rw [a.matrices_natural v]
    exact (a.vertexIso v).quantity_comm S q xs
  fixed f S _ _ s x := by
    rw [a.matrices_natural]
    exact a.fixed f S s x
  square e S _ _ s x := by
    rw [a.matrices_natural, a.matrices_natural]
    exact a.square e S s x
  parameter p S _ _ := by
    rw [a.matrices_natural]
    exact a.parameter p S

/-- Extraction after extension recovers all original matrices. -/
@[simp] theorem toNative_ofNative (a : WholeDiagramComparison D E) :
    (ofNative a).toNative = a := by
  apply WholeDiagramComparison.matrices_injective
  funext v
  exact PolynomialBasisFamily.toNaturalIso_toBasisFamily (a.matrices v)

/-- Extension after extraction recovers the complete original native arrow. -/
@[simp] theorem ofNative_toNative (a : WholeDiagramMatrixComparison D E) :
    ofNative a.toNative = a := by
  apply ext
  funext v
  exact PolynomialBasisFamily.toNaturalIso_toBasisFamily (a.matrices v)

/-- The candidate comparison identity, expressed by all original identity matrices. -/
def refl (D : SemanticDiagram P R) : WholeDiagramMatrixComparison D D :=
  ofNative (WholeDiagramComparison.refl D)

/-- Compose every incident occurrence through the same intermediate vertex. -/
def trans (a : WholeDiagramMatrixComparison D E) (b : WholeDiagramMatrixComparison E F) :
    WholeDiagramMatrixComparison D F := ofNative (a.toNative.trans b.toNative)

/-- Invert the whole comparison simultaneously, without inverting any diagram edge. -/
def symm (a : WholeDiagramMatrixComparison D E) : WholeDiagramMatrixComparison E D :=
  ofNative a.toNative.symm

/-- Composition has precisely the original forward-map product order. -/
theorem trans_matrices (a : WholeDiagramMatrixComparison D E)
    (b : WholeDiagramMatrixComparison E F) (v : P.shape.Vertex) :
    (a.trans b).matrices v = b.matrices v * a.matrices v := by
  funext s
  apply Units.ext
  change ((b.matrices v).natural.comp (a.matrices v).natural).matrices s = _
  rw [← PolynomialBasisFamily.natural_mul, PolynomialBasisFamily.natural_matrices]
  rfl

/-- Reversing the whole comparison uses the original inverse matrices. -/
theorem symm_matrices (a : WholeDiagramMatrixComparison D E) (v : P.shape.Vertex) :
    a.symm.matrices v = (a.matrices v)⁻¹ := by
  change (a.matrices v).toNaturalIso.symm.toBasisFamily = _
  rw [NaturalLinearStateIso.symm_toBasisFamily,
    PolynomialBasisFamily.toNaturalIso_toBasisFamily]

end WholeDiagramMatrixComparison

/-- Every original native whole comparison and every arbitrary matrix
comparison are recovered, including independent inverse families. -/
def wholeDiagramMatrixHomEquiv (D E : SemanticDiagram P R) :
    WholeDiagramMatrixComparison D E ≃ WholeDiagramComparison D E where
  toFun := WholeDiagramMatrixComparison.toNative
  invFun := WholeDiagramMatrixComparison.ofNative
  left_inv := WholeDiagramMatrixComparison.ofNative_toNative
  right_inv := WholeDiagramMatrixComparison.toNative_ofNative

/-- Definition 8.5's whole coefficient candidates with all shared GL
comparisons. Objects retain the actual CAN-0 coefficient arrays and inverses. -/
instance candidateDiagramGroupoid : Groupoid (CandidateDiagram P R) where
  Hom c d := WholeDiagramMatrixComparison c.toSemantic d.toSemantic
  id c := WholeDiagramMatrixComparison.refl c.toSemantic
  comp a b := a.trans b
  id_comp a := by
    apply (wholeDiagramMatrixHomEquiv _ _).injective
    change (WholeDiagramMatrixComparison.ofNative
      ((WholeDiagramMatrixComparison.refl _).toNative.trans a.toNative)).toNative = _
    simp only [WholeDiagramMatrixComparison.toNative_ofNative,
      WholeDiagramMatrixComparison.refl, WholeDiagramComparison.refl_trans]
    rfl
  comp_id a := by
    apply (wholeDiagramMatrixHomEquiv _ _).injective
    change (WholeDiagramMatrixComparison.ofNative
      (a.toNative.trans (WholeDiagramMatrixComparison.refl _).toNative)).toNative = _
    simp only [WholeDiagramMatrixComparison.toNative_ofNative,
      WholeDiagramMatrixComparison.refl, WholeDiagramComparison.trans_refl]
    rfl
  assoc a b c := by
    apply (wholeDiagramMatrixHomEquiv _ _).injective
    simp only [wholeDiagramMatrixHomEquiv, Equiv.coe_fn_mk,
      WholeDiagramMatrixComparison.trans, WholeDiagramMatrixComparison.toNative_ofNative,
      WholeDiagramComparison.trans_assoc]
  inv a := a.symm
  inv_comp a := by
    apply (wholeDiagramMatrixHomEquiv _ _).injective
    simp only [wholeDiagramMatrixHomEquiv, Equiv.coe_fn_mk,
      WholeDiagramMatrixComparison.trans, WholeDiagramMatrixComparison.symm,
      WholeDiagramMatrixComparison.refl, WholeDiagramMatrixComparison.toNative_ofNative,
      WholeDiagramComparison.symm_trans]
  comp_inv a := by
    apply (wholeDiagramMatrixHomEquiv _ _).injective
    simp only [wholeDiagramMatrixHomEquiv, Equiv.coe_fn_mk,
      WholeDiagramMatrixComparison.trans, WholeDiagramMatrixComparison.symm,
      WholeDiagramMatrixComparison.refl, WholeDiagramMatrixComparison.toNative_ofNative,
      WholeDiagramComparison.trans_symm]

/-- Whole evaluation acts on every arbitrary shared GL comparison through
its all-algebra natural extension. -/
def candidateDiagramEvaluation : CandidateDiagram P R ⥤ SemanticDiagram P R where
  obj := CandidateDiagram.toSemantic
  map := WholeDiagramMatrixComparison.toNative
  map_id _ := WholeDiagramMatrixComparison.toNative_ofNative _
  map_comp _ _ := WholeDiagramMatrixComparison.toNative_ofNative _

/-- All original native Hom sets, without a fullness or faithfulness premise. -/
def candidateDiagramEvaluationFullyFaithful :
    (candidateDiagramEvaluation (P := P) (R := R)).FullyFaithful where
  preimage := WholeDiagramMatrixComparison.ofNative
  map_preimage := WholeDiagramMatrixComparison.toNative_ofNative
  preimage_map := WholeDiagramMatrixComparison.ofNative_toNative

/-- CAN-0's original whole-object inverse gives essential surjectivity;
all-Hom recovery is the independent GL/native correspondence above. -/
instance : (candidateDiagramEvaluation (P := P) (R := R)).IsEquivalence where
  faithful := candidateDiagramEvaluationFullyFaithful.faithful
  full := candidateDiagramEvaluationFullyFaithful.full
  essSurj := ⟨fun D => ⟨D.toCandidate, ⟨eqToIso D.toCandidate_toSemantic⟩⟩⟩

/-- Definition 8.5 at a fixed translation index: the entire matrix
candidate groupoid evaluates equivalently to the independent native one. -/
def candidateDiagramEquivalence : CandidateDiagram P R ≌ SemanticDiagram P R :=
  candidateDiagramEvaluation.asEquivalence

end SHIGURE.ConstrainedChanges
