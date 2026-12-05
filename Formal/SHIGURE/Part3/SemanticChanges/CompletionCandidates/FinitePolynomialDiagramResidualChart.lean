import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingFinitePresentationSupport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RestrictionCoefficientTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart
import Mathlib.Data.Fintype.EquivFin

/-! # The finite residual chart of the original polynomial diagram

The universal raw point has one variable for every original primitive,
generator-matrix and parameter entry. All literal residual coefficients define
the locus. Finiteness uses their actual coefficient supports, without replacing
the full monomial quantifiers or adding a residual-degree hypothesis.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory PolynomialRealizations MvPolynomial

namespace PolynomialDiagramSpec

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- The unrestricted common coordinate algebra, with each original entry once. -/
abbrev Ambient := MvPolynomial P.Coordinate k

/-- An independently variable entry for every original raw component. -/
def universalRaw : P.RawData P.Ambient where
  coefficients v c := X (.inl ⟨v, c⟩)
  matrices e s i j := X (.inr (.inl ⟨e, s, i, j⟩))
  parameters p i := X (.inr (.inr ⟨p, i⟩))

/-- The closed fixed inclusion injects total symbols into the finite ambient signature. -/
instance fixedTotalFinite (f : P.FixedBlock) : Finite (P.fixedSignature f).Total :=
  Finite.of_injective (P.fixedNames f).val.onTotal (P.fixedNames f).property.2.1

/-- The closed fixed inclusion injects quantity symbols into the finite ambient signature. -/
instance fixedQuantityFinite (f : P.FixedBlock) : Finite (P.fixedSignature f).Quantity :=
  Finite.of_injective (P.fixedNames f).val.onQuantity (P.fixedNames f).property.2.2.2.2

/-- Residual slots retain their actual vertex or edge, primitive and output;
their monomial types are deliberately not part of the finite slot. -/
abbrev ResidualSlot :=
  (Σ v : P.shape.Vertex, Σ l : P.LawName v, Fin (P.rank v (P.equation v l).result)) ⊕
  ((Σ e : P.shape.Edge, Σ f : (P.signature e.1).Total,
    Fin (P.rank e.2.1 ((P.interpretation e).onSort ((P.signature e.1).totalArity f).output))) ⊕
  ((Σ e : P.shape.Edge, Σ q : (P.signature e.1).Quantity,
    Fin (P.rank e.2.1 ((P.interpretation e).onSort ((P.signature e.1).quantityArity q).output))) ⊕
  ((Σ f : P.FixedBlock, Σ op : (P.fixedSignature f).Total,
    Fin (P.fixedRank f ((P.fixedSignature f).totalArity op).output)) ⊕
   (Σ f : P.FixedBlock, Σ q : (P.fixedSignature f).Quantity,
    Fin (P.fixedRank f ((P.fixedSignature f).quantityArity q).output)))))

/-- Finite vertices, Laws, primitives, fixed blocks and output ranks give finite residual
slots; monomial indices remain unrestricted. -/
instance residualSlotFinite : Finite P.ResidualSlot := by
  unfold ResidualSlot
  infer_instance

/-- Each slot retains its own original typed input-coordinate space. -/
def residualVariables : P.ResidualSlot → Type u
  | .inl ⟨v, l, _⟩ => InputCoordinate (P.rank v) (P.equation v l).context
  | .inr (.inl ⟨e, f, _⟩) => InputCoordinate (P.rank e.1) ((P.signature e.1).totalArity f).inputs
  | .inr (.inr (.inl ⟨e, q, _⟩)) =>
    InputCoordinate (P.rank e.1) ((P.signature e.1).quantityArity q).inputs
  | .inr (.inr (.inr (.inl ⟨f, op, _⟩))) =>
    InputCoordinate (P.fixedRank f) ((P.fixedSignature f).totalArity op).inputs
  | .inr (.inr (.inr (.inr ⟨f, q, _⟩))) =>
    InputCoordinate (P.fixedRank f) ((P.fixedSignature f).quantityArity q).inputs

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The literal pre-Law residuals of any supplied raw data, including fixed data. -/
def residualPolynomial (x : P.RawData R) :
    (s : P.ResidualSlot) → MvPolynomial (P.residualVariables s) R
  | .inl ⟨v, l, j⟩ => (P.equation v l).residual (x.vertex v) j
  | .inr (.inl ⟨e, f, j⟩) => totalStructureLinearResidual (P.interpretation e)
    (x.vertex e.1) (x.vertex e.2.1) (x.matrices e) f j
  | .inr (.inr (.inl ⟨e, q, j⟩)) => quantityStructureLinearResidual (P.interpretation e)
    (x.vertex e.1) (x.vertex e.2.1) (x.matrices e) q j
  | .inr (.inr (.inr (.inl ⟨f, op, j⟩))) => fixedTotalResidual
    (P.fixedNames f).val (P.fixedRanks f) (x.vertex (P.fixedVertex f))
      ((P.fixedData f).baseChange (algebraMap k R)) op j
  | .inr (.inr (.inr (.inr ⟨f, q, j⟩))) => fixedQuantityResidual
    (P.fixedNames f).val (P.fixedRanks f) (x.vertex (P.fixedVertex f))
      ((P.fixedData f).baseChange (algebraMap k R)) q j

/-- Specialization recovers the whole original raw vertex on all algebras. -/
theorem universal_vertex_specialize (x : P.RawData R) (v : P.shape.Vertex) :
    (P.universalRaw.vertex v).baseChange (aeval x.coordinates).toRingHom = x.vertex v := by
  have entries : (fun c => (aeval x.coordinates) (P.universalRaw.coefficients v c)) =
      x.coefficients v := by
    funext c
    change (aeval x.coordinates) (X (.inl ⟨v, c⟩)) = x.coefficients v c
    rw [aeval_X]
    rfl
  have h := boundedPrimitivePolynomialEquiv_baseChange (d := P.degree v)
    (aeval x.coordinates).toRingHom (P.universalRaw.coefficients v)
  exact h.symm.trans (congrArg (fun c =>
    (boundedPrimitivePolynomialEquiv (P.degree v) c).val) entries)

/-- Every entry of every generator matrix is recovered, not only fixed entries. -/
theorem universal_matrix_specialize (x : P.RawData R) (e : P.shape.Edge) :
    (P.universalRaw.matrices e).map (aeval x.coordinates).toRingHom = x.matrices e := by
  funext s i j
  change (aeval x.coordinates) (X (.inr (.inl ⟨e, s, i, j⟩))) = x.matrices e s i j
  rw [aeval_X]
  rfl

/-- Evaluating the universal base change of fixed data recovers its original coefficient base
change. -/
private theorem fixedData_specialize (x : P.RawData R) (f : P.FixedBlock) :
    ((P.fixedData f).baseChange (algebraMap k P.Ambient)).baseChange
      (aeval x.coordinates).toRingHom = (P.fixedData f).baseChange (algebraMap k R) := by
  have scalars : (aeval x.coordinates).toRingHom.comp (algebraMap k P.Ambient) =
      algebraMap k R := by
    ext a
    exact (aeval x.coordinates).commutes a
  rw [NaturalStructure.baseChange_comp, scalars]

/-- Specialization commutes with each actual heterogeneous residual polynomial. -/
theorem residual_specialize (x : P.RawData R) (s : P.ResidualSlot) :
    MvPolynomial.map (aeval x.coordinates).toRingHom
      (P.residualPolynomial P.universalRaw s) = P.residualPolynomial x s := by
  rcases s with ⟨v, l, j⟩ | (⟨e, f, j⟩ | (⟨e, q, j⟩ | (⟨f, op, j⟩ | ⟨f, q, j⟩)))
  · dsimp only [residualPolynomial]
    have transport := ActualPolynomialEquation.residual_baseChange
      (R := P.Ambient) (S := R) (sig := P.signature v) (rank := P.rank v)
      (P.equation v l) (P.universalRaw.vertex v) (aeval x.coordinates).toRingHom j
    exact transport.symm.trans (congrArg
      (fun A : NaturalStructure R (P.signature v) (P.rank v) => (P.equation v l).residual A j)
      (P.universal_vertex_specialize x v))
  · dsimp only [residualPolynomial]
    have transport := totalStructureLinearResidual_baseChange
      (R := P.Ambient) (R' := R) (T₀ := P.theory e.1) (T₁ := P.theory e.2.1)
      (m := P.rank e.1) (n := P.rank e.2.1) (P.interpretation e)
      (P.universalRaw.vertex e.1) (P.universalRaw.vertex e.2.1)
      (P.universalRaw.matrices e) (aeval x.coordinates).toRingHom f j
    have vertices := congrArg₂ (fun
      (A : NaturalStructure R (P.signature e.1) (P.rank e.1))
      (B : NaturalStructure R (P.signature e.2.1) (P.rank e.2.1)) =>
        totalStructureLinearResidual (P.interpretation e) A B
          ((P.universalRaw.matrices e).map (aeval x.coordinates).toRingHom) f j)
      (P.universal_vertex_specialize x e.1) (P.universal_vertex_specialize x e.2.1)
    have matrices := congrArg (fun M : StateMatrices R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1) => totalStructureLinearResidual (P.interpretation e)
        (x.vertex e.1) (x.vertex e.2.1) M f j) (P.universal_matrix_specialize x e)
    exact transport.symm.trans (vertices.trans matrices)
  · dsimp only [residualPolynomial]
    have transport := quantityStructureLinearResidual_baseChange
      (R := P.Ambient) (R' := R) (T₀ := P.theory e.1) (T₁ := P.theory e.2.1)
      (m := P.rank e.1) (n := P.rank e.2.1) (P.interpretation e)
      (P.universalRaw.vertex e.1) (P.universalRaw.vertex e.2.1)
      (P.universalRaw.matrices e) (aeval x.coordinates).toRingHom q j
    have vertices := congrArg₂ (fun
      (A : NaturalStructure R (P.signature e.1) (P.rank e.1))
      (B : NaturalStructure R (P.signature e.2.1) (P.rank e.2.1)) =>
        quantityStructureLinearResidual (P.interpretation e) A B
          ((P.universalRaw.matrices e).map (aeval x.coordinates).toRingHom) q j)
      (P.universal_vertex_specialize x e.1) (P.universal_vertex_specialize x e.2.1)
    have matrices := congrArg (fun M : StateMatrices R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1) => quantityStructureLinearResidual (P.interpretation e)
        (x.vertex e.1) (x.vertex e.2.1) M q j) (P.universal_matrix_specialize x e)
    exact transport.symm.trans (vertices.trans matrices)
  · dsimp only [residualPolynomial]
    have transport := fixedTotalResidual_baseChange (R := P.Ambient) (R' := R)
      (S := P.fixedSignature f) (T := P.signature (P.fixedVertex f))
      (rank := P.rank (P.fixedVertex f)) (fixedRank := P.fixedRank f)
      (P.fixedNames f).val (P.fixedRanks f) (P.universalRaw.vertex (P.fixedVertex f))
      ((P.fixedData f).baseChange (algebraMap k P.Ambient))
      (aeval x.coordinates).toRingHom op j
    exact transport.symm.trans (congrArg₂ (fun
      (A : NaturalStructure R (P.signature (P.fixedVertex f)) (P.rank (P.fixedVertex f)))
      (D : NaturalStructure R (P.fixedSignature f) (P.fixedRank f)) =>
        fixedTotalResidual (P.fixedNames f).val (P.fixedRanks f) A D op j)
      (P.universal_vertex_specialize x (P.fixedVertex f)) (P.fixedData_specialize x f))
  · dsimp only [residualPolynomial]
    have transport := fixedQuantityResidual_baseChange (R := P.Ambient) (R' := R)
      (S := P.fixedSignature f) (T := P.signature (P.fixedVertex f))
      (rank := P.rank (P.fixedVertex f)) (fixedRank := P.fixedRank f)
      (P.fixedNames f).val (P.fixedRanks f) (P.universalRaw.vertex (P.fixedVertex f))
      ((P.fixedData f).baseChange (algebraMap k P.Ambient))
      (aeval x.coordinates).toRingHom q j
    exact transport.symm.trans (congrArg₂ (fun
      (A : NaturalStructure R (P.signature (P.fixedVertex f)) (P.rank (P.fixedVertex f)))
      (D : NaturalStructure R (P.fixedSignature f) (P.fixedRank f)) =>
        fixedQuantityResidual (P.fixedNames f).val (P.fixedRanks f) A D q j)
      (P.universal_vertex_specialize x (P.fixedVertex f)) (P.fixedData_specialize x f))

/-- Every original residual coefficient is the specialization of its universal coefficient. -/
theorem residual_coeff_specialize (x : P.RawData R) (s : P.ResidualSlot)
    (ν : P.residualVariables s →₀ ℕ) :
    aeval x.coordinates (coeff ν (P.residualPolynomial P.universalRaw s)) =
      coeff ν (P.residualPolynomial x s) := by
  have h := congrArg (coeff ν) (P.residual_specialize x s)
  simpa only [coeff_map] using h

end PolynomialDiagramSpec

/-- Entrywise coefficient mapping commutes with the original interpretation transport. -/
private theorem pathMatrix_cast_map {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    {P : PolynomialDiagramSpec k} {a b : P.shape.Vertex}
    {i j : Interpretation (P.theory a) (P.theory b)} (same : i = j)
    (M : StateMatrices R i.onSort (P.rank a) (P.rank b)) (f : R →+* S) :
    (cast (congrArg (fun v : Interpretation (P.theory a) (P.theory b) =>
      StateMatrices R v.onSort (P.rank a) (P.rank b)) same) M).map f =
      cast (congrArg (fun v : Interpretation (P.theory a) (P.theory b) =>
        StateMatrices S v.onSort (P.rank a) (P.rank b)) same) (M.map f) := by
  cases same
  rfl

/-- Coefficient mapping preserves the identity matrix at every finite rank, including rank
zero. -/
private theorem stateMatrix_identity_map {R S : Type u} [CommRing R] [CommRing S]
    {σ : Type u} (m : σ → ℕ) (f : R →+* S) :
    (StateMatrices.identity R m).map f = StateMatrices.identity S m := by
  funext s i j
  simp only [StateMatrices.map_apply, StateMatrices.identity, Matrix.one_apply]
  split_ifs <;> simp only [map_one, map_zero]

/-- Entrywise coefficient mapping preserves the original typed matrix product. -/
private theorem stateMatrix_comp_map {R S : Type u} [CommRing R] [CommRing S]
    {σ τ υ : Type u} {a : σ → τ} {b : τ → υ}
    {m : σ → ℕ} {n : τ → ℕ} {p : υ → ℕ}
    (N : StateMatrices R b n p) (M : StateMatrices R a m n) (f : R →+* S) :
    (N.comp M).map f = (N.map f).comp (M.map f) := by
  funext s i j
  simp only [StateMatrices.comp, StateMatrices.map_apply, Matrix.mul_apply, map_sum, map_mul]

/-- Entrywise specialization preserves every path matrix with its original casts. -/
theorem diagramPathMatrix_map {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    (P : PolynomialDiagramSpec k)
    (M : (e : P.shape.Edge) → StateMatrices R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1)) (f : R →+* S)
    {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (diagramPathMatrix P M p).map f = diagramPathMatrix P (fun e => (M e).map f) p := by
  induction p with
  | nil =>
    simp only [diagramPathMatrix]
    rw [pathMatrix_cast_map (P.pathInterpretation_nil _).symm, stateMatrix_identity_map]
  | @cons b c p e ih =>
    simp only [diagramPathMatrix]
    rw [pathMatrix_cast_map (P.pathInterpretation_cons p e).symm, stateMatrix_comp_map]
    exact congrArg
      (fun N : StateMatrices S (P.pathInterpretation p).onSort (P.rank a) (P.rank b) =>
        cast (congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
          StateMatrices S i.onSort (P.rank a) (P.rank c))
            (P.pathInterpretation_cons p e).symm) (((M ⟨b, c, e⟩).map f).comp N)) ih

namespace PolynomialDiagramSpec

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- Evaluating universal generator matrices recovers the original matrix along every path. -/
private theorem universal_pathMatrix_specialize {R : Type u} [CommRing R] [Algebra k R]
    (x : P.RawData R)
    {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (diagramPathMatrix P P.universalRaw.matrices p).map (aeval x.coordinates).toRingHom =
      diagramPathMatrix P x.matrices p := by
  have entries : (fun e => (P.universalRaw.matrices e).map
      (aeval x.coordinates).toRingHom) = x.matrices := by
    funext e
    exact P.universal_matrix_specialize x e
  exact (diagramPathMatrix_map P P.universalRaw.matrices (aeval x.coordinates).toRingHom p).trans
    (congrArg (fun M => diagramPathMatrix P M p) entries)

/-- Scalar slots retain all shared matrix equations, named path entries and
the original extra equations. Marked inverse equations already occur as paths. -/
abbrev ScalarSlot :=
  (Σ e : P.shape.Edge, Σ s : {s // s ∈ P.sharedSorts e},
    Fin (P.rank e.2.1 ((P.interpretation e).onSort s.val)) × Fin (P.rank e.1 s.val)) ⊕
  ((Σ r : P.shape.RelationName, Σ s : (P.signature (P.shape.source r)).SortType,
    Fin (P.rank (P.shape.target r) ((P.pathInterpretation (P.shape.left r)).onSort s)) ×
      Fin (P.rank (P.shape.source r) s)) ⊕ P.EquationName)

/-- Finite shared-sort entries, named path entries and extra equations give finite scalar
slots. -/
instance scalarSlotFinite : Finite P.ScalarSlot := by
  unfold ScalarSlot
  infer_instance

/-- Original scalar residuals evaluated on arbitrary raw data. -/
def scalarResidual {R : Type u} [CommRing R] [Algebra k R]
    (x : P.RawData R) : P.ScalarSlot → R
  | .inl ⟨e, s, i, j⟩ => x.matrices e s.val i j -
    (if Fin.cast (P.sharedRanks e s.val s.property) i = j then 1 else 0)
  | .inr (.inl ⟨r, s, i, j⟩) =>
    diagramPathMatrix P x.matrices (P.shape.left r) s i j -
      diagramPathMatrix P x.matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) i) j
  | .inr (.inr i) => aeval x.coordinates (P.extraEquation i)

/-- The scalar conditions as actual polynomials over the one common ambient. -/
def scalarPolynomial : P.ScalarSlot → P.Ambient
  | .inl ⟨e, s, i, j⟩ => P.universalRaw.matrices e s.val i j -
    (if Fin.cast (P.sharedRanks e s.val s.property) i = j then 1 else 0)
  | .inr (.inl ⟨r, s, i, j⟩) =>
    diagramPathMatrix P P.universalRaw.matrices (P.shape.left r) s i j -
      diagramPathMatrix P P.universalRaw.matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) i) j
  | .inr (.inr i) => P.extraEquation i

/-- Every scalar polynomial specializes to its original matrix or equation residual. -/
theorem scalar_specialize {R : Type u} [CommRing R] [Algebra k R]
    (x : P.RawData R) (s : P.ScalarSlot) :
    aeval x.coordinates (P.scalarPolynomial s) = P.scalarResidual x s := by
  rcases s with ⟨e, s, i, j⟩ | (⟨r, s, i, j⟩ | i)
  · change aeval x.coordinates (P.universalRaw.matrices e s.val i j -
      (if Fin.cast (P.sharedRanks e s.val s.property) i = j then 1 else 0)) =
        x.matrices e s.val i j -
          (if Fin.cast (P.sharedRanks e s.val s.property) i = j then 1 else 0)
    rw [map_sub]
    have h := congrArg (fun M : StateMatrices R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1) => M s.val i j) (P.universal_matrix_specialize x e)
    change aeval x.coordinates (P.universalRaw.matrices e s.val i j) = x.matrices e s.val i j at h
    by_cases hij : Fin.cast (P.sharedRanks e s.val s.property) i = j
    · simpa only [if_pos hij, map_one] using congrArg (fun a : R => a - 1) h
    · simpa only [if_neg hij, map_zero] using congrArg (fun a : R => a - 0) h
  · change aeval x.coordinates (_ - _) = _
    rw [map_sub]
    have hl := congrArg (fun M : StateMatrices R (P.pathInterpretation (P.shape.left r)).onSort
      (P.rank (P.shape.source r)) (P.rank (P.shape.target r)) => M s i j)
        (P.universal_pathMatrix_specialize x (P.shape.left r))
    have hr := congrArg (fun M : StateMatrices R (P.pathInterpretation (P.shape.right r)).onSort
      (P.rank (P.shape.source r)) (P.rank (P.shape.target r)) => M s
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) i) j)
        (P.universal_pathMatrix_specialize x (P.shape.right r))
    exact congrArg₂ (· - ·) hl hr
  · rfl

/-- A finite union of the actual nonzero residual coefficients, together with
the finite scalar conditions. No monomial universe has been truncated. -/
def finiteGenerators : Finset P.Ambient := by
  classical
  letI := Fintype.ofFinite P.ScalarSlot
  exact finitePolynomialCoefficients (P.residualPolynomial P.universalRaw) ∪
    Finset.univ.image P.scalarPolynomial

/-- Every original residual coefficient lies in the span of the finite set. -/
theorem residual_coeff_mem_span (s : P.ResidualSlot) (ν : P.residualVariables s →₀ ℕ) :
    coeff ν (P.residualPolynomial P.universalRaw s) ∈
      Ideal.span (P.finiteGenerators : Set P.Ambient) := by
  classical
  apply (Ideal.span_mono (show
    (finitePolynomialCoefficients (P.residualPolynomial P.universalRaw) : Set P.Ambient) ⊆
      (P.finiteGenerators : Set P.Ambient) from fun a ha => Finset.mem_union.mpr (Or.inl ha)))
  exact coeff_mem_span_finitePolynomialCoefficients (P.residualPolynomial P.universalRaw) s ν

/-- Every original scalar condition is retained among the finite generators. -/
theorem scalar_mem_generators (s : P.ScalarSlot) : P.scalarPolynomial s ∈ P.finiteGenerators := by
  classical
  letI := Fintype.ofFinite P.ScalarSlot
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))

/-- The full ideal still quantifies every original monomial coefficient. -/
def residualIdeal : Ideal P.Ambient := Ideal.span
  ({c | ∃ (s : P.ResidualSlot) (ν : P.residualVariables s →₀ ℕ),
    c = coeff ν (P.residualPolynomial P.universalRaw s)} ∪ Set.range P.scalarPolynomial)

/-- The finite coefficient union generates precisely the full original ideal. -/
theorem residualIdeal_eq_span_finiteGenerators :
    P.residualIdeal = Ideal.span (P.finiteGenerators : Set P.Ambient) := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro c (⟨s, ν, rfl⟩ | ⟨s, rfl⟩)
    · exact P.residual_coeff_mem_span s ν
    · exact Ideal.subset_span (P.scalar_mem_generators s)
  · apply Ideal.span_le.mpr
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨s, hs⟩ := (mem_finitePolynomialCoefficients
        (P.residualPolynomial P.universalRaw) c).1 hc
      obtain ⟨ν, _, rfl⟩ := mem_coeffs_iff.mp hs
      exact Ideal.subset_span (Or.inl ⟨s, ν, rfl⟩)
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
      exact Ideal.subset_span (Or.inr ⟨s, rfl⟩)

/-- Finite generation follows from actual supports, including constant coefficients. -/
theorem residualIdeal_fg : P.residualIdeal.FG :=
  ⟨P.finiteGenerators, P.residualIdeal_eq_span_finiteGenerators.symm⟩

end PolynomialDiagramSpec

namespace CandidateDiagram

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} (c : CandidateDiagram P R)

/-- The candidate Law, primitive and fixed-reduct equations annihilate every residual
coefficient. -/
private theorem residual_zero (s : P.ResidualSlot) (ν : P.residualVariables s →₀ ℕ) :
    coeff ν (P.residualPolynomial c.data s) = 0 := by
  rcases s with ⟨v, l, j⟩ | (⟨e, f, j⟩ | (⟨e, q, j⟩ | (⟨f, op, j⟩ | ⟨f, q, j⟩)))
  · exact c.laws v l j ν
  · exact c.total e f j ν
  · exact c.quantity e q j ν
  · exact (c.fixed f).1 op j ν
  · exact (c.fixed f).2 q j ν

/-- Candidate shared matrices, named paths and extra equations annihilate the scalar
residuals. -/
private theorem scalar_zero (s : P.ScalarSlot) : P.scalarResidual c.data s = 0 := by
  rcases s with ⟨e, s, i, j⟩ | (⟨r, s, i, j⟩ | i)
  · exact sub_eq_zero.mpr (c.shared e s.val s.property i j)
  · exact sub_eq_zero.mpr (c.relations r s i j)
  · exact c.equations i

/-- Every finite generator vanishes on every original coefficient candidate. -/
theorem generators_vanish : ∀ g ∈ P.finiteGenerators, aeval c.data.coordinates g = 0 := by
  classical
  intro g hg
  rcases Finset.mem_union.mp hg with hg | hg
  · obtain ⟨s, hs⟩ := (mem_finitePolynomialCoefficients
      (P.residualPolynomial P.universalRaw) g).1 hg
    obtain ⟨ν, _, rfl⟩ := mem_coeffs_iff.mp hs
    exact (P.residual_coeff_specialize c.data s ν).trans (c.residual_zero s ν)
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hg
    exact (P.scalar_specialize c.data s).trans (c.scalar_zero s)

end CandidateDiagram

namespace PolynomialDiagramSpec

open ConstrainedChanges AlgebraicGeometry Opposite

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- The finite residual generators and unit conditions reconstruct all original candidate
fields through the residual ideal. -/
private def candidateOfVanishing {R : Type u} [CommRing R] [Algebra k R]
    (x : P.RawData R) (vanishes : ∀ g ∈ P.finiteGenerators, aeval x.coordinates g = 0)
    (units : ∀ i, IsUnit (aeval x.coordinates (P.unitValue i))) : CandidateDiagram P R := by
  have kernel : Ideal.span (P.finiteGenerators : Set P.Ambient) ≤
      RingHom.ker (aeval x.coordinates).toRingHom :=
      Ideal.span_le.mpr (fun g hg => vanishes g hg)
  have coefficients (s : P.ResidualSlot) (ν : P.residualVariables s →₀ ℕ) :
      coeff ν (P.residualPolynomial x s) = 0 :=
    (P.residual_coeff_specialize x s ν).symm.trans (kernel (P.residual_coeff_mem_span s ν))
  have scalar (s : P.ScalarSlot) : P.scalarResidual x s = 0 :=
    (P.scalar_specialize x s).symm.trans (vanishes _ (P.scalar_mem_generators s))
  exact {
    data := x
    laws := fun v l j ν => coefficients (.inl ⟨v, l, j⟩) ν
    total := fun e f j ν => coefficients (.inr (.inl ⟨e, f, j⟩)) ν
    quantity := fun e q j ν => coefficients (.inr (.inr (.inl ⟨e, q, j⟩))) ν
    shared := fun e s hs i j => sub_eq_zero.mp (scalar (.inl ⟨e, ⟨s, hs⟩, i, j⟩))
    relations := fun r s i j => sub_eq_zero.mp (scalar (.inr (.inl ⟨r, s, i, j⟩)))
    fixed := fun f => ⟨
      fun op j ν => coefficients (.inr (.inr (.inr (.inl ⟨f, op, j⟩)))) ν,
      fun q j ν => coefficients (.inr (.inr (.inr (.inr ⟨f, q, j⟩)))) ν⟩
    equations := fun i => scalar (.inr (.inr i))
    unitInverse := fun i => ↑((units i).unit⁻¹)
    unitEquation := fun i => (units i).val_inv_mul }

/-- Finite enumeration only numbers the original coordinate type. -/
abbrev coordinateCount : ℕ := @Fintype.card P.Coordinate (Fintype.ofFinite P.Coordinate)

/-- Numbering is a bijection of the entire original coordinate type. -/
def coordinateEnumeration : P.Coordinate ≃ Fin P.coordinateCount := by
  classical
  letI := Fintype.ofFinite P.Coordinate
  exact Fintype.equivFin P.Coordinate

/-- The original finite unit conditions retain their own indices. -/
abbrev unitCount : ℕ := @Fintype.card P.UnitName (Fintype.ofFinite P.UnitName)

/-- Numbering retains every original unit-condition label. -/
def unitEnumeration : P.UnitName ≃ Fin P.unitCount := by
  classical
  letI := Fintype.ofFinite P.UnitName
  exact Fintype.equivFin P.UnitName

/-- Enumerate the finite residual generator set as the numbered equations of the chart. -/
private def generatorAt (i : Fin P.finiteGenerators.card) : P.Ambient :=
  (P.finiteGenerators.equivFin.symm i).val

/-- Each numbered chart equation is a member of the original finite residual generator set. -/
private theorem generatorAt_mem (i : Fin P.finiteGenerators.card) :
    P.generatorAt i ∈ P.finiteGenerators := (P.finiteGenerators.equivFin.symm i).property

/-- Numbering an original finite generator and reading it back returns the same polynomial. -/
private theorem generatorAt_enumeration (g : P.Ambient) (hg : g ∈ P.finiteGenerators) :
    P.generatorAt (P.finiteGenerators.equivFin ⟨g, hg⟩) = g := by
  change (P.finiteGenerators.equivFin.symm (P.finiteGenerators.equivFin ⟨g, hg⟩)).val = g
  rw [Equiv.symm_apply_apply]

/-- The actual finite polynomial equation-and-unit chart; inverse variables
are supplied by the existing chart construction. -/
def chart : PolynomialEvaluationChart k where
  coordinateCount := P.coordinateCount
  equationCount := P.finiteGenerators.card
  unitCount := P.unitCount
  equation i := rename P.coordinateEnumeration (P.generatorAt i)
  unitValue i := rename P.coordinateEnumeration (P.unitValue (P.unitEnumeration.symm i))

/-- Numbering coordinates preserves the complete raw data without any equations. -/
def chartRawEquiv (R : Type u) : (Fin P.coordinateCount → R) ≃ P.RawData R where
  toFun x := (P.rawCoordinateEquiv R).symm (fun c => x (P.coordinateEnumeration c))
  invFun x := fun i => P.rawCoordinateEquiv R x (P.coordinateEnumeration.symm i)
  left_inv x := by
    funext i
    change (P.rawCoordinateEquiv R ((P.rawCoordinateEquiv R).symm _))
      (P.coordinateEnumeration.symm i) = x i
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  right_inv x := by
    apply (P.rawCoordinateEquiv R).injective
    funext c
    change (P.rawCoordinateEquiv R ((P.rawCoordinateEquiv R).symm _)) c = _
    rw [Equiv.apply_symm_apply]
    change P.rawCoordinateEquiv R x
      (P.coordinateEnumeration.symm (P.coordinateEnumeration c)) = P.rawCoordinateEquiv R x c
    rw [Equiv.symm_apply_apply]

/-- Numbered chart coordinates recover the full primitive, matrix and parameter readout. -/
private theorem chartRawEquiv_coordinates (R : Type u) (x : Fin P.coordinateCount → R) :
    P.rawCoordinateEquiv R (P.chartRawEquiv R x) = fun c => x (P.coordinateEnumeration c) := by
  change P.rawCoordinateEquiv R ((P.rawCoordinateEquiv R).symm
    (fun c => x (P.coordinateEnumeration c))) = fun c => x (P.coordinateEnumeration c)
  exact (P.rawCoordinateEquiv R).apply_symm_apply _

/-- Coordinate renaming identifies chart evaluation with evaluation on the full raw data. -/
private theorem chart_eval_rename {R : Type u} [CommRing R] [Algebra k R]
    (x : Fin P.coordinateCount → R) (q : P.Ambient) :
    aeval x (rename P.coordinateEnumeration q) =
      aeval (P.chartRawEquiv R x).coordinates q := by
  rw [aeval_rename]
  exact congrArg (fun y : P.Coordinate → R => aeval y q)
    (P.chartRawEquiv_coordinates R x).symm

/-- Generator enumeration turns the chart equations into vanishing of every finite residual
generator. -/
private theorem chartPoint_vanishes {R : Type u} [CommRing R] [Algebra k R]
    (x : P.chart.Point (R := R)) :
    ∀ g ∈ P.finiteGenerators, aeval (P.chartRawEquiv R x.val).coordinates g = 0 := by
  intro g hg
  let i := P.finiteGenerators.equivFin ⟨g, hg⟩
  have h := x.property.1 i
  change aeval x.val (rename P.coordinateEnumeration (P.generatorAt i)) = 0 at h
  have evaluate := P.chart_eval_rename x.val (P.generatorAt i)
  have generator : P.generatorAt i = g := P.generatorAt_enumeration g hg
  exact (congrArg (fun q : P.Ambient => aeval (P.chartRawEquiv R x.val).coordinates q)
    generator).symm.trans (evaluate.symm.trans h)

/-- Unit enumeration recovers each original unit polynomial from the chart point conditions. -/
private theorem chartPoint_units {R : Type u} [CommRing R] [Algebra k R]
    (x : P.chart.Point (R := R)) (i : P.UnitName) :
    IsUnit (aeval (P.chartRawEquiv R x.val).coordinates (P.unitValue i)) := by
  have h := x.property.2 (P.unitEnumeration i)
  change IsUnit (aeval x.val (rename P.coordinateEnumeration
    (P.unitValue (P.unitEnumeration.symm (P.unitEnumeration i))))) at h
  have values := congrArg P.unitValue (P.unitEnumeration.symm_apply_apply i)
  have evaluate := (P.chart_eval_rename x.val
    (P.unitValue (P.unitEnumeration.symm (P.unitEnumeration i)))).trans
      (congrArg (fun q : P.Ambient => aeval (P.chartRawEquiv R x.val).coordinates q) values)
  exact Eq.mp (congrArg IsUnit evaluate) h

/-- Recover a full candidate from a chart point using its residual vanishing and unit
conditions. -/
private def candidateOfPoint {R : Type u} [CommRing R] [Algebra k R]
    (x : P.chart.Point (R := R)) : CandidateDiagram P R :=
  P.candidateOfVanishing (P.chartRawEquiv R x.val) (P.chartPoint_vanishes x) (P.chartPoint_units x)

/-- Retain all candidate coordinates in a chart point using finite residual vanishing and unit
equations. -/
private def pointOfCandidate {R : Type u} [CommRing R] [Algebra k R]
    (c : CandidateDiagram P R) : P.chart.Point (R := R) := by
  let x := (P.chartRawEquiv R).symm c.data
  have raw : P.chartRawEquiv R x = c.data := (P.chartRawEquiv R).apply_symm_apply c.data
  refine ⟨x, ?_⟩
  constructor
  · intro i
    change aeval x (rename P.coordinateEnumeration (P.generatorAt i)) = 0
    exact (P.chart_eval_rename x (P.generatorAt i)).trans
      ((congrArg (fun y : P.RawData R => aeval y.coordinates (P.generatorAt i)) raw).trans
        (c.generators_vanish _ (P.generatorAt_mem i)))
  · intro i
    change IsUnit (aeval x (rename P.coordinateEnumeration (P.unitValue (P.unitEnumeration.symm i))))
    have evaluate := (P.chart_eval_rename x (P.unitValue (P.unitEnumeration.symm i))).trans
      (congrArg (fun y : P.RawData R => aeval y.coordinates
        (P.unitValue (P.unitEnumeration.symm i))) raw)
    exact Eq.mpr (congrArg IsUnit evaluate)
      (isUnit_iff_exists_inv'.mpr ⟨c.unitInverse (P.unitEnumeration.symm i),
        c.unitEquation (P.unitEnumeration.symm i)⟩)

/-- All independent coefficient candidates are precisely the points of the
finite chart, with their unique original unit inverse entries recovered. -/
def chartPointCandidateEquiv {R : Type u} [CommRing R] [Algebra k R] :
    P.chart.Point (R := R) ≃ CandidateDiagram P R where
  toFun := P.candidateOfPoint
  invFun := P.pointOfCandidate
  left_inv x := by
    apply Subtype.ext
    apply (P.chartRawEquiv R).injective
    change P.chartRawEquiv R ((P.chartRawEquiv R).symm (P.candidateOfPoint x).data) =
      P.chartRawEquiv R x.val
    rw [Equiv.apply_symm_apply]; rfl
  right_inv c := by
    have data : (P.candidateOfPoint (P.pointOfCandidate c)).data = c.data :=
      (P.chartRawEquiv R).apply_symm_apply c.data
    apply CandidateDiagram.eq_of_data_inverse_eq data
    funext i
    have left := (P.candidateOfPoint (P.pointOfCandidate c)).unitEquation i
    change (P.candidateOfPoint (P.pointOfCandidate c)).unitInverse i *
      aeval (P.candidateOfPoint (P.pointOfCandidate c)).data.coordinates (P.unitValue i) = 1 at left
    rw [data] at left
    have unit : IsUnit (aeval c.data.coordinates (P.unitValue i)) :=
      isUnit_iff_exists_inv'.mpr ⟨c.unitInverse i, c.unitEquation i⟩
    exact unit.mul_right_cancel (left.trans (c.unitEquation i).symm)

/-- The actual coordinate algebra represents all original candidates. -/
def ringPointCandidateEquiv {R : Type u} [CommRing R] [Algebra k R] :
    (P.chart.CoordinateRing →ₐ[k] R) ≃ CandidateDiagram P R :=
  P.chart.pointEquiv.trans P.chartPointCandidateEquiv

/-- Ring points recover every independently supplied semantic diagram. -/
def ringPointSemanticEquiv {R : Type u} [CommRing R] [Algebra k R] :
    (P.chart.CoordinateRing →ₐ[k] R) ≃ SemanticDiagram P R :=
  P.ringPointCandidateEquiv.trans (candidateDiagramObjectEquiv P)

/-- The actual relative Spec represents the independent semantic objects on
the global section algebra of every test scheme over Spec k. -/
def schemePointSemanticEquiv
    (T : Over (Scheme.Spec.obj (op (CommRingCat.of k)))) :
    letI := SHIGURE.globalSectionsAlgebra T
    (T ⟶ SHIGURE.specOver P.chart.CoordinateRing) ≃ SemanticDiagram P Γ(T.left, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra T
  exact (P.chart.schemePointEquiv T).trans
    (P.chartPointCandidateEquiv.trans (candidateDiagramObjectEquiv P))

end PolynomialDiagramSpec

end SHIGURE.SemanticChanges.CompletionCandidates
