import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMultilinearRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGeneratedEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidates

/-! # The polynomial presentation of the two ledgers

Example 8.7 uses one unary declaration for each of the projection, inclusion
and compaction maps. The atomic carrier also carries the fixed update amounts.
The two vector Laws are the translated update conditions after cancelling the
initial state. The native typing rows impose linearity over each test algebra.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.LedgerPresentation

open CategoryTheory MvPolynomial WrittenDiagram PolynomialDiagramSchema
open SHIGURE.SemanticChanges

/-- The atomic carrier is sort 0 and the split carrier is sort 1. The
projection, inclusion and compaction are primitives 0, 1 and 2. -/
abbrev signature : DiagramSignature where
  carrierCount := 2
  rank := Fin.cases 1 (fun _ => 2)
  primitiveCount := 3
  arity _ := 1
  input f _ := Fin.cases 1 (fun _ => 0) f
  output := Fin.cases 0 (fun _ => 1)
  degree _ := 1
  fixedSort s := s = 0
  fixedPrimitive _ := False
  fixedPrimitive_input _ h := h.elim
  fixedPrimitive_output _ h := h.elim
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0
  fixedCount := 0
  fixedCarrier := Fin.elim0
  parameterCount := 0

private abbrev atom : Fin signature.carrierCount := 0
private abbrev project : Fin signature.primitiveCount := 0
private abbrev inclusionPrimitive : Fin signature.primitiveCount := 1
private abbrev compact : Fin signature.primitiveCount := 2

variable {k R : Type u} [CommRing k] [CommRing R]

private abbrev atomicContext : Fin 1 → Fin signature.typedShape.sortCount :=
  fun _ => signature.originalSort atom

private def applyPrimitive (f : Fin signature.primitiveCount)
    (x : signature.typedShape.Term k atomicContext (signature.originalSort (signature.input f 0))) :
    signature.typedShape.Term k atomicContext (signature.originalSort (signature.output f)) :=
  @PolynomialChangeShape.Term.primitive signature.typedShape k 1 atomicContext f (fun _ => x)

private abbrev preservationLaw (f : Fin 2) : TypedDiagramEquation signature k where
  variableCount := 1
  lawContext := atomicContext
  output := signature.originalSort atom
  left := Fin.cases (applyPrimitive project (applyPrimitive inclusionPrimitive (.variable 0)))
    (fun _ => applyPrimitive project (applyPrimitive compact (.variable 0))) f
  right := Fin.cases (.variable 0) (fun _ => .zero _) f

/-- The written Laws are `p(i(x)) = x` and `p(j(x)) = 0` in the original
signature. They are compiled before any coefficient condition is formed. -/
abbrev display (k : Type u) [CommRing k] : Display signature k where
  kind _ := false
  lawCount := 2
  law := preservationLaw
  translationCount := 0
  translation := Fin.elim0
  pathCount := 0
  path := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private def fixedValues : FixedValues signature k := fun f => f.property.elim

private abbrev LinearRow :=
  Σ f : Fin signature.primitiveCount, Fin (signature.rank (signature.output f))

private def linearRow (q : LinearRow) : ScalarEquation signature k :=
  NativeTyping.row q.1 q.2

/-- The same generated presentation drives the object and matrix-word rules
of Theorem 8.6 for Example 8.7. -/
def presentation (k : Type u) [CommRing k] : Presentation signature k :=
  ((display k).schema.generatedPresentation fixedValues).appendEquations linearRow

private abbrev Vector (T : Type u) (s : Fin signature.carrierCount) :=
  Fin (signature.rank s) → T

private abbrev TypedVector (T : Type u) (s : Fin signature.carrierCount) :=
  Fin (signature.typedShape.rank (signature.originalSort s)) → T

private def fromTyped {T : Type u} {s : Fin signature.carrierCount} (x : TypedVector T s) :
    Vector T s :=
  fun j => x (Fin.cast (signature.typedRank_original s).symm j)

private def toTyped {T : Type u} {s : Fin signature.carrierCount} (x : Vector T s) :
    TypedVector T s :=
  fun j => x (Fin.cast (signature.typedRank_original s) j)

private theorem fromTyped_injective {T : Type u} {s : Fin signature.carrierCount} :
    Function.Injective (fromTyped (T := T) (s := s)) := by
  intro x y h
  funext j
  have h' := congrFun h (Fin.cast (signature.typedRank_original s) j)
  simpa only [fromTyped, Fin.cast_cast, Fin.cast_eq_self] using h'

private theorem fromTyped_toTyped {T : Type u} {s : Fin signature.carrierCount} (x : Vector T s) :
    fromTyped (toTyped x) = x := by
  funext j
  simp only [fromTyped, toTyped, Fin.cast_cast, Fin.cast_eq_self]

private def unaryValue (B : SemanticData signature R) (f : Fin signature.primitiveCount)
    {T : Type u} [CommRing T] [Algebra R T] (x : Vector T (signature.input f 0)) :
    Vector T (signature.output f) :=
  fun j => (B.primitive f j).run (fun i => x i.2)

private theorem eval_primitive (B : SemanticData signature R) (c : k →+* R)
    {T : Type u} [CommRing T] [Algebra R T] (f : Fin signature.primitiveCount)
    (x : Fin 1 → TypedVector T atom)
    (t : signature.typedShape.Term k atomicContext (signature.originalSort (signature.input f 0))) :
    fromTyped (s := signature.output f) (B.evalTyped c x (applyPrimitive f t)) =
      unaryValue B f (fromTyped (s := signature.input f 0) (B.evalTyped c x t)) := by
  funext j
  simp only [fromTyped, applyPrimitive, SemanticData.evalTyped, unaryValue, Fin.cast_cast, Fin.cast_eq_self]
  rfl

private def encodePrimitive (f : Fin signature.primitiveCount)
    (F : NaturalLinearMap R (signature.rank (signature.input f 0))
      (signature.rank (signature.output f))) :
    NaturalPolynomialMap R (signature.InputCoordinate f) (Fin (signature.rank (signature.output f))) :=
  fun j =>
    { run {T} _ _ x := F.run (S := T) (fun i => x ⟨0, i⟩) j
      natural := fun g x => congrFun (F.natural g (fun i => x ⟨0, i⟩)) j }

/-- Read the natural linear map of a named primitive of the ledger display. -/
def declaredMap (A : LedgerData R) :
    (f : Fin signature.primitiveCount) → NaturalLinearMap R (signature.rank (signature.input f 0))
      (signature.rank (signature.output f)) :=
  Fin.cases A.projection (Fin.cases A.inclusion (Fin.cases A.compaction (fun i => i.elim0)))

/-- The independent natural ledger maps supply exactly the three native
operations of the display on every test algebra. -/
def encodeData (A : LedgerData R) : SemanticData signature R where
  primitive f := encodePrimitive f (declaredMap A f)
  edge e := e.elim0
  frame e := e.elim0
  frameInverse e := e.elim0
  parameter := Fin.elim0

private theorem unaryValue_encodeData (A : LedgerData R) (f : Fin signature.primitiveCount)
    {T : Type u} [CommRing T] [Algebra R T] (x : Vector T (signature.input f 0)) :
    unaryValue (encodeData A) f x = (declaredMap A f).run x := rfl

private def unaryMap (B : SemanticData signature R) (f : Fin signature.primitiveCount)
    (h : NativeTyping.Multilinear B f) :
    NaturalLinearMap R (signature.rank (signature.input f 0)) (signature.rank (signature.output f)) where
  run {S} _ _ :=
    { toFun := unaryValue B f
      map_add' := by
        obtain ⟨F, hF⟩ := h S
        let L := (MultilinearMap.ofSubsingleton S (Vector S (signature.input f 0))
          (Vector S (signature.output f)) (0 : Fin 1)).symm F
        have hL (x : Vector S (signature.input f 0)) : L x = unaryValue B f x := hF (fun _ => x)
        intro x y
        simp only [← hL, map_add]
      map_smul' := by
        obtain ⟨F, hF⟩ := h S
        let L := (MultilinearMap.ofSubsingleton S (Vector S (signature.input f 0))
          (Vector S (signature.output f)) (0 : Fin 1)).symm F
        have hL (x : Vector S (signature.input f 0)) : L x = unaryValue B f x := hF (fun _ => x)
        intro a x
        simp only [← hL, map_smul, RingHom.id_apply] }
  natural g x := funext fun j => (B.primitive f j).natural g (fun i => x i.2)

private theorem encodePrimitive_unaryMap (B : SemanticData signature R)
    (f : Fin signature.primitiveCount) (h : NativeTyping.Multilinear B f) :
    encodePrimitive f (unaryMap B f h) = B.primitive f := by
  funext j
  apply NaturalScalarOperation.ext
  funext T _ _ x
  change (B.primitive f j).run (fun i => x ⟨0, i.2⟩) = (B.primitive f j).run x
  congr 1
  funext i
  obtain ⟨i, z⟩ := i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  rfl

private theorem encodeData_typed (A : LedgerData R) (f : Fin signature.primitiveCount) :
    NativeTyping.Multilinear (encodeData A) f := by
  intro T _ _
  refine ⟨MultilinearMap.ofSubsingleton T (Vector T (signature.input f 0))
    (Vector T (signature.output f)) (0 : Fin 1) (declaredMap A f).run, ?_⟩
  intro x
  rfl

/-- Coefficients are the linear forms of the matrices of the original maps. -/
theorem encodeData_coefficients (A : LedgerData R) (f : Fin signature.primitiveCount) :
    (encodeData A).coefficients.primitive f =
      matrixPolynomial (declaredMap A f).matrix
        (fun z => X (⟨0, z⟩ : signature.InputCoordinate f)) := by
  funext j
  change (declaredMap A f).run (S := MvPolynomial (signature.InputCoordinate f) R)
    (fun z => X (⟨0, z⟩ : signature.InputCoordinate f)) j = _
  rw [NaturalLinearMap.run_eq_mulVec]
  simp only [matrixPolynomial, Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.algebraMap_eq]

private theorem encodeData_degree (A : LedgerData R) : (encodeData A).coefficients.DegreeBounded := by
  classical
  intro f j ν h
  rw [encodeData_coefficients]
  simp only [matrixPolynomial, coeff_sum, coeff_C_mul]
  apply Finset.sum_eq_zero
  intro i _
  have hν : Finsupp.single (⟨0, i⟩ : signature.InputCoordinate f) 1 ≠ ν := by
    intro e
    rw [← e] at h
    change 1 < (Finsupp.single _ 1).sum (fun _ n => n) at h
    simp at h
  rw [coeff_X', if_neg hν, mul_zero]

private theorem encodeData_injective : Function.Injective (encodeData (R := R)) := by
  intro A B h
  cases A with
  | mk p i j =>
    cases B with
    | mk p' i' j' =>
      congr 1
      · apply NaturalLinearMap.ext
        funext T _ _
        apply LinearMap.ext
        intro x
        simpa only [unaryValue_encodeData, declaredMap, project, Fin.cases_zero, Fin.cases_succ] using
          congrArg (fun C : SemanticData signature R => unaryValue C project (T := T) x) h
      · apply NaturalLinearMap.ext
        funext T _ _
        apply LinearMap.ext
        intro x
        simpa only [unaryValue_encodeData, declaredMap, inclusionPrimitive, Fin.cases_zero, Fin.cases_succ] using
          congrArg (fun C : SemanticData signature R => unaryValue C inclusionPrimitive (T := T) x) h
      · apply NaturalLinearMap.ext
        funext T _ _
        apply LinearMap.ext
        intro x
        simpa only [unaryValue_encodeData, declaredMap, compact, Fin.cases_zero, Fin.cases_succ] using
          congrArg (fun C : SemanticData signature R => unaryValue C compact (T := T) x) h

private theorem typed_laws_iff (c : k →+* R) (B : SemanticData signature R) :
    (∀ f, EquationHolds c B ((display k).law f)) ↔
      ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Vector T atom),
        unaryValue B project (unaryValue B inclusionPrimitive x) = x ∧
        unaryValue B project (unaryValue B compact x) = 0 := by
  constructor
  · intro h T _ _ x
    have hi := congrArg (fromTyped (s := atom)) (h 0 T (fun _ => toTyped x))
    have hj := congrArg (fromTyped (s := atom)) (h 1 T (fun _ => toTyped x))
    change fromTyped (B.evalTyped c (fun _ => toTyped x)
      (applyPrimitive project (applyPrimitive inclusionPrimitive (.variable 0)))) = fromTyped (toTyped x) at hi
    change fromTyped (B.evalTyped c (fun _ => toTyped x)
      (applyPrimitive project (applyPrimitive compact (.variable 0)))) = 0 at hj
    rw [eval_primitive, eval_primitive] at hi hj
    change unaryValue B project (unaryValue B inclusionPrimitive (fromTyped (toTyped x))) =
      fromTyped (toTyped x) at hi
    change unaryValue B project (unaryValue B compact (fromTyped (toTyped x))) = 0 at hj
    rw [fromTyped_toTyped] at hi hj
    exact ⟨hi, hj⟩
  · intro h f
    fin_cases f
    · intro T _ _ x
      apply fromTyped_injective (s := atom)
      change fromTyped (B.evalTyped c x (applyPrimitive project (applyPrimitive inclusionPrimitive (.variable 0)))) =
        fromTyped (x 0)
      rw [eval_primitive, eval_primitive]
      exact (h T (fromTyped (x 0))).1
    · intro T _ _ x
      apply fromTyped_injective (s := atom)
      change fromTyped (B.evalTyped c x (applyPrimitive project (applyPrimitive compact (.variable 0)))) = 0
      rw [eval_primitive, eval_primitive]
      exact (h T (fromTyped (x 0))).2

private theorem ledger_laws_iff (A : LedgerData R) :
    (∀ (T : Type u) [CommRing T] [Algebra R T] (x : Vector T atom),
      A.projection.run (A.inclusion.run x) = x ∧ A.projection.run (A.compaction.run x) = 0) ↔
    A.Preserves := by
  constructor
  · intro h T _ _ x u t
    exact ⟨by rw [map_add, (h T u).1], by rw [map_add, (h T t).2, add_zero]⟩
  · intro h T _ _ x
    simpa only [zero_add, map_zero] using h T 0 x x

private theorem semantic_iff (c : k →+* R) (B : SemanticData signature R) :
    SemanticAdmissible (presentation k) c B ↔
      B.coefficients.DegreeBounded ∧
      (∀ f, NativeTyping.Multilinear B f) ∧
      (∀ (T : Type u) [CommRing T] [Algebra R T] (x : Vector T atom),
        unaryValue B project (unaryValue B inclusionPrimitive x) = x ∧
        unaryValue B project (unaryValue B compact x) = 0) := by
  rw [presentation, Presentation.semanticAdmissible_append_iff]
  constructor
  · rintro ⟨⟨hd, he, _, _, _⟩, ht⟩
    have hl := (((display k).schema.generated_equations_iff fixedValues c B).mp he).1
    exact ⟨hd, fun f => (NativeTyping.rows_iff B c f).mp (fun j => ht ⟨f, j⟩),
      (typed_laws_iff c B).mp (((display k).laws_iff c B).mp hl).1⟩
  · rintro ⟨hd, ht, hl⟩
    have hv := (typed_laws_iff c B).mpr hl
    have he := ((display k).laws_iff c B).mpr ⟨hv, fun i => i.elim0, fun i => i.elim0⟩
    exact ⟨⟨hd, ((display k).schema.generated_equations_iff fixedValues c B).mpr
      ⟨he, fun f => f.property.elim⟩, fun _ _ _ a => a.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun ⟨f, j⟩ => (NativeTyping.rows_iff B c f).mpr (ht f) j⟩

/-- Evaluating the generated coordinate tests is exactly the original ledger
preservation property on every coefficient algebra. -/
theorem encodeData_admissible_iff (c : k →+* R) (A : LedgerData R) :
    SemanticAdmissible (presentation k) c (encodeData A) ↔ A.Preserves := by
  rw [semantic_iff]
  constructor
  · intro h
    apply (ledger_laws_iff A).mp
    simpa only [unaryValue_encodeData, declaredMap, project, inclusionPrimitive, compact, Fin.cases_zero,
      Fin.cases_succ] using h.2.2
  · intro h
    refine ⟨encodeData_degree A, encodeData_typed A, ?_⟩
    simpa only [unaryValue_encodeData, declaredMap, project, inclusionPrimitive, compact, Fin.cases_zero,
      Fin.cases_succ] using (ledger_laws_iff A).mpr h

/-- Insert the given ledger maps as independent semantic data of the generated rules. -/
def encodeObject (c : k →+* R) (A : LedgerSemantic R) :
    SemanticObject (presentation k) c :=
  ⟨encodeData A.val, (encodeData_admissible_iff c A.val).mpr A.property⟩

private def decodeData (c : k →+* R) (B : SemanticObject (presentation k) c) : LedgerData R :=
  let ht := ((semantic_iff c B.val).mp B.property).2.1
  ⟨unaryMap B.val project (ht project), unaryMap B.val inclusionPrimitive (ht inclusionPrimitive),
    unaryMap B.val compact (ht compact)⟩

private theorem encodeData_decodeData (c : k →+* R) (B : SemanticObject (presentation k) c) :
    encodeData (decodeData c B) = B.val := by
  apply SemanticData.ext
  · funext f
    let ht := ((semantic_iff c B.val).mp B.property).2.1
    fin_cases f
    · exact encodePrimitive_unaryMap B.val project (ht project)
    · exact encodePrimitive_unaryMap B.val inclusionPrimitive (ht inclusionPrimitive)
    · exact encodePrimitive_unaryMap B.val compact (ht compact)
  all_goals
    funext i
    exact i.elim0

/-- Read the three genuine natural linear maps of an admissible rule value. -/
def decodeObject (c : k →+* R) (B : SemanticObject (presentation k) c) :
    LedgerSemantic R :=
  ⟨decodeData c B, (encodeData_admissible_iff c _).mp (by
    rw [encodeData_decodeData]
    exact B.property)⟩

/-- The generated presentation has all independent ledger objects and only those,
with inverse maps recovering the original operations on all algebras. -/
def objects (c : k →+* R) : LedgerSemantic R ≃ SemanticObject (presentation k) c where
  toFun := encodeObject c
  invFun := decodeObject c
  left_inv A := by
    apply Subtype.ext
    apply encodeData_injective
    exact encodeData_decodeData c (encodeObject c A)
  right_inv B := Subtype.ext (encodeData_decodeData c B)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.LedgerPresentation
