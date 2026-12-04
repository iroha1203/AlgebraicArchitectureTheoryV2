import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization
import Mathlib.Algebra.TrivSqZeroExt

/-! # A nullary Law and the original square-zero Law on one rank-one chart

The nullary observation is prescribed to be one. The unary native quantity
is linear in its input, and a Part II scalar Law squares its value. Both
Laws occur in the same canonical presentation. The square-zero extension
supplies a nonzero linear coefficient for the quantity.
-/

universe scalarExampleU
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.ScalarLawExamples

open CategoryTheory MvPolynomial WrittenDiagram
open DeclaredQuantity NativeTyping SHIGURE.StackQuantities
open scoped BigOperators

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .shared (fun _ => True) ⟨0, trivial⟩
  rank _ := 1
  primitiveCount := 2
  primitiveOwner _ := .privateAt 0
  arity f := f.val
  input _ _ := 0
  output _ := 0
  degree _ := 1
  kind f := decide (f = 1)
  inputAt _ _ _ _ := trivial
  outputAt _ _ _ := trivial
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource g := g.elim0
  fixedTarget g := g.elim0
  parameterCount := 0

private abbrev Dual := TrivSqZeroExt ℤ ℤ

private def epsilon : Dual := TrivSqZeroExt.inr 1

private abbrev coeffMap : ℤ →+* Dual := algebraMap ℤ Dual

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

/-- The two original primitives are the nullary value `a` and the linear quantity `b * x`. -/
private def datum (a b : Dual) : SyntaxData V.signature Dual where
  primitive f _ :=
    if f = (0 : Fin 2) then C a else C b * ∏ i : Fin (V.signature.arity f), X ⟨i, (0 : Fin 1)⟩
  edge _ := 0
  frame i := (noFrame i).elim
  frameInverse i := (noFrame i).elim
  parameter := Fin.elim0

private theorem datum_degree (a b : Dual) : (datum a b).DegreeBounded := by
  intro f j n h
  apply coeff_eq_zero_of_totalDegree_lt
  change _ < n.sum (fun _ e => e)
  refine lt_of_le_of_lt ?_ h
  let p : MvPolynomial (V.signature.InputCoordinate f) Dual := ∏ i : Fin f.val, X ⟨i, (0 : Fin 1)⟩
  change (if f = (0 : Fin 2) then C a else C b * p).totalDegree ≤ 1
  have hp : p.totalDegree ≤ f.val := by
    calc
      _ ≤ ∑ i : Fin f.val,
          (X ⟨i, (0 : Fin 1)⟩ : MvPolynomial (V.signature.InputCoordinate f) Dual).totalDegree :=
        totalDegree_finset_prod _ _
      _ = f.val := by simp
  split
  · rw [totalDegree_C]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hp.trans (Nat.le_of_lt_succ f.isLt)

private def nullaryArguments {n : ℕ} {Γ : Fin n → Fin V.signature.typedShape.sortCount}
    (i : Fin (V.signature.arity (0 : Fin 2))) :
    V.signature.typedShape.Term ℤ Γ (V.signature.originalSort (V.signature.input (0 : Fin 2) i)) := nomatch i

/-- The fixed-sort output of the nullary primitive is required to equal one. -/
private def nullaryLaw : ScalarLaw V.signature ℤ where
  variableCount := 0
  lawContext := Fin.elim0
  left := .variable (ScalarProbe.primitive (0 : Fin 2)
    (V.shared_is_fixed (V.output (0 : Fin 2)) trivial) nullaryArguments (0 : Fin 1))
  right := .scalar 1

/-- Only the unary quantity has a native multilinear declaration. -/
private def profile : Profile V.signature V.kind :=
  fun f => if f = (1 : Fin 2) then
    .native (fun _ => V.shared_is_fixed (V.output f) trivial) else .polynomial

private theorem profile_marked : (profile (1 : Fin 2)).nativeFlag = true := rfl

private theorem original_is_quantity (f : Fin profile.signature.primitiveCount) :
    profile.original f = (1 : Fin 2) := by
  have marked : (profile (profile.original f)).nativeFlag = true :=
    ((Finite.equivFin profile.Named).symm f).property
  by_contra h
  rw [profile, if_neg h] at marked
  contradiction

private def nativeName : Fin profile.signature.primitiveCount :=
  Finite.equivFin profile.Named ⟨(1 : Fin 2), profile_marked⟩

private theorem native_name_arity : profile.signature.arity nativeName = 1 :=
  congrArg Fin.val (original_is_quantity nativeName)

private def component : Component profile.signature profile.quantityKind := by
  have quantity : profile.quantityKind nativeName = true :=
    congrArg V.kind (original_is_quantity nativeName)
  exact ⟨⟨nativeName, (0 : Fin 1)⟩, quantity, profile.quantity_fixed nativeName quantity⟩

private abbrev context : Fin 1 → Fin profile.signature.carrierCount := fun _ => (0 : Fin 1)

private def quantityApplication : DeclaredQuantity.Source profile.signature ℤ profile.quantityKind context :=
  .quantity component (fun _ => @DeclaredQuantity.Word.var profile.signature ℤ profile.quantityKind 1 context 0)

private def square : DeclaredQuantity.Law profile.signature ℤ profile.quantityKind :=
  ⟨1, context, .mul quantityApplication quantityApplication, .scalar 0⟩

/-- Module arguments in the original Part II syntax of the selected declarations. -/
private abbrev NativeInput (p : LinearInputType (Sorts profile.signature) Sets) :=
  ModuleInputTerm (k := ℤ) (σ := DeclaredQuantity.signature profile.signature profile.quantityKind)
    setSignature (inputs context) p

private def nativeVariable : NativeInput (moduleSort profile.signature (0 : Fin 1)) :=
  @ModuleInputTerm.variable ℤ (Sorts profile.signature) Sets
    (DeclaredQuantity.signature profile.signature profile.quantityKind) setSignature (inputs context) (0 : Fin 1)

/-- The unary primitive takes the declared tensor argument `v ⊗ 1`. -/
private def unaryArgument {m : ℕ} (hm : m = 1) :
    NativeInput (domain profile.signature (fun _ : Fin m => (0 : Fin 1))) := by
  subst m
  exact .tensor nativeVariable (.scalar 1)

private theorem unary_argument_eq_tuple {m : ℕ} (hm : m = 1) :
    unaryArgument hm = DeclaredQuantity.tuple (D := profile.signature) (k := ℤ)
      (kind := profile.quantityKind) (Γ := context) (fun _ : Fin m => (0 : Fin 1))
      (fun _ => nativeVariable) := by
  subst m
  rfl

private def rawApplication : ScalarLawTerm setSignature (inputs context)
    (quantities profile.signature ℤ profile.quantityKind) :=
  .quantity ⟨component⟩ (unaryArgument native_name_arity)

private theorem raw_application_eq_native : rawApplication = quantityApplication.native := by
  let q : (quantities profile.signature ℤ profile.quantityKind).Quantity := ⟨component⟩
  exact congrArg (ScalarLawTerm.quantity (τ := setSignature) (V := inputs context) q)
    (unary_argument_eq_tuple native_name_arity)

/-- The genuine Part II scalar tree has a multiplication of two applications
of the same quantity to the same vector, with scalar zero on the right. -/
private def rawSquare : NativeLaw profile.signature ℤ profile.quantityKind where
  count := 1
  ctx := context
  lhs := .mul rawApplication rawApplication
  rhs := .scalar 0

private theorem raw_square_eq_native :
    rawSquare = ⟨square.count, square.ctx, square.lhs.native, square.rhs.native⟩ :=
  congrArg (fun t => (⟨1, context, .mul t t, .scalar 0⟩ : NativeLaw profile.signature ℤ profile.quantityKind))
    raw_application_eq_native

private abbrev nativeSource : NativeTyping.Source V.signature ℤ V.kind V.vertexCount where
  profile := profile
  lawCount := 1
  lawVertex _ := 0
  law _ := rawSquare

private abbrev declarations : VertexSignatures.Declarations V ℤ where
  translation i := i.1.elim0
  strict p := p.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.val.elim0
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 1
  scalarLawVertex _ := 0
  scalarLaw _ := nullaryLaw
  scalarLawSupported _ :=
    ⟨fun i => i.elim0, ⟨⟨⟨⟨0, trivial⟩, rfl⟩⟩, rfl, fun i => i.elim0⟩, trivial⟩
  native := nativeSource
  nativeLawSupported _ := by
    change VertexSignatures.ScalarLawCompiler.NativeOccursAt (V := V) profile.original 0 rawSquare
    rw [raw_square_eq_native]
    exact VertexSignatures.ScalarLawCompiler.native_tuple_occursAt
      (V := V) profile.original 0 square (fun _ => rfl) (fun _ => trivial)
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private abbrev NativeSquareHolds (a b : Dual) : Prop :=
  letI := coeffMap.toAlgebra
  RawHolds (profile.restrict (datum a b).evaluate) profile.quantity_fixed rawSquare

private theorem nullary_value (a b : Dual) {T : Type} [CommRing T] [Algebra Dual T]
    (x : ∀ i : Fin nullaryLaw.variableCount,
      Fin (V.signature.typedShape.rank (nullaryLaw.lawContext i)) → T) :
    ScalarFormula.eval coeffMap (datum a b).evaluate x nullaryLaw.left = algebraMap Dual T a := by
  let y (i : V.signature.InputCoordinate (0 : Fin 2)) : T := (datum a b).evaluate.evalTyped coeffMap x
    (nullaryArguments i.1) ((V.signature.typedInputEquiv (0 : Fin 2)) i).2
  change aeval y (C a) = algebraMap Dual T a
  exact aeval_C y a

private theorem nullary_holds_iff (a b : Dual) :
    nullaryLaw.Holds coeffMap (datum a b).evaluate ↔ a = 1 := by
  constructor
  · intro h
    have e := h Dual (fun i => Fin.elim0 i)
    rw [nullary_value] at e
    change a = algebraMap Dual Dual (coeffMap 1) at e
    simpa only [map_one] using e
  · rintro rfl T _ _ x
    change ScalarFormula.eval coeffMap (datum 1 b).evaluate x nullaryLaw.left =
      algebraMap Dual T (coeffMap 1)
    exact (nullary_value 1 b x).trans (congrArg (algebraMap Dual T) (map_one coeffMap).symm)

private theorem eval_scaled_variables {I : Type} {n : ℕ} {T : Type} [CommRing T] [Algebra Dual T]
    (b : Dual) (y : I → T) (coordinate : Fin n → I) :
    aeval y (C b * ∏ i, X (coordinate i)) = algebraMap Dual T b * ∏ i, y (coordinate i) := by
  simp only [map_mul, aeval_C, map_prod, aeval_X]

private theorem evaluated_primitive_run {D : DiagramSignature} {R T : Type scalarExampleU}
    [CommRing R] [CommRing T] [Algebra R T] (A : SyntaxData D R)
    (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f))) (y : D.InputCoordinate f → T) :
    (A.evaluate.primitive f j).run y = aeval y (A.primitive f j) := rfl

private theorem datum_primitive_nonnullary (a b : Dual) (f : Fin 2) (j : Fin 1) (h : f ≠ 0) :
    (datum a b).primitive f j =
      C b * ∏ i : Fin (V.signature.arity f), X ⟨i, (0 : Fin 1)⟩ := by
  let p : MvPolynomial (V.signature.InputCoordinate f) Dual := ∏ i : Fin f.val, X ⟨i, (0 : Fin 1)⟩
  change (if f = (0 : Fin 2) then C a else C b * p) = C b * p
  exact if_neg h

private theorem nonnullary_run (a b : Dual) (f : Fin 2) (j : Fin 1) (h : f ≠ 0)
    {T : Type} [CommRing T] [Algebra Dual T] (y : V.signature.InputCoordinate f → T) :
    ((datum a b).evaluate.primitive f j).run y =
      algebraMap Dual T b * ∏ i : Fin (V.signature.arity f), y ⟨i, (0 : Fin 1)⟩ := by
  refine (evaluated_primitive_run (datum a b) f j y).trans ?_
  refine (congrArg (fun p : MvPolynomial (V.signature.InputCoordinate f) Dual => aeval y p)
    (datum_primitive_nonnullary a b f j h)).trans ?_
  exact eval_scaled_variables b y (fun i : Fin (V.signature.arity f) => ⟨i, (0 : Fin 1)⟩)

private theorem original_ne_nullary (f : Fin profile.signature.primitiveCount) :
    profile.original f ≠ (0 : Fin 2) :=
  fun h => (by decide : (1 : Fin 2) ≠ 0) ((original_is_quantity f).symm.trans h)

private theorem native_run (a b : Dual) (f : Fin profile.signature.primitiveCount) (j : Fin 1)
    {T : Type} [CommRing T] [Algebra Dual T] (y : profile.signature.InputCoordinate f → T) :
    ((profile.restrict (datum a b).evaluate).primitive f j).run y =
      algebraMap Dual T b * ∏ i : Fin (profile.signature.arity f), y ⟨i, (0 : Fin 1)⟩ :=
  nonnullary_run a b (profile.original f) j (original_ne_nullary f) y

private theorem typed_quantity (a b : Dual) (f : Fin profile.signature.primitiveCount) :
    NativeTyping.Multilinear (profile.restrict (datum a b).evaluate) f := by
  intro T _ _
  refine ⟨(MultilinearMap.mkPiRing T (Fin (profile.signature.arity f))
    (fun _ : Fin 1 => algebraMap Dual T b)).compLinearMap (fun _ => LinearMap.proj (0 : Fin 1)), ?_⟩
  intro x
  funext j
  change (∏ i, x i (0 : Fin 1)) * algebraMap Dual T b =
    ((profile.restrict (datum a b).evaluate).primitive f j).run (fun i => x i.1 i.2)
  rw [native_run, mul_comm]

private theorem unary_product {m : ℕ} (h : m = 1) {T : Type} [CommMonoid T] (a : T) :
    (∏ _ : Fin m, a) = a := by
  subst m
  exact Fin.prod_univ_one _

private theorem quantity_value (a b : Dual) {T : Type} [CommRing T] [Algebra Dual T]
    (x : ∀ i : Fin 1, Fin (profile.signature.rank (context i)) → T) :
    quantityApplication.run coeffMap (profile.restrict (datum a b).evaluate) x =
      algebraMap Dual T b * x 0 (0 : Fin 1) := by
  change ((profile.restrict (datum a b).evaluate).primitive nativeName (0 : Fin 1)).run
    (fun i => x 0 i.2) = _
  rw [native_run]
  change algebraMap Dual T b * (∏ _ : Fin (profile.signature.arity nativeName), x 0 (0 : Fin 1)) = _
  rw [unary_product native_name_arity]

private theorem square_holds_iff (a b : Dual) :
    square.Holds coeffMap (profile.restrict (datum a b).evaluate) ↔ b * b = 0 := by
  have test {T : Type} [CommRing T] [Algebra Dual T]
      (x : ∀ i : Fin 1, Fin (profile.signature.rank (context i)) → T) :
      square.lhs.run coeffMap (profile.restrict (datum a b).evaluate) x =
        (algebraMap Dual T b * x 0 (0 : Fin 1)) ^ 2 := by
    change quantityApplication.run coeffMap (profile.restrict (datum a b).evaluate) x *
      quantityApplication.run coeffMap (profile.restrict (datum a b).evaluate) x = _
    rw [quantity_value, pow_two]
  constructor
  · intro h
    have e := h Dual (fun _ _ => 1)
    rw [test] at e
    change (b * 1) ^ 2 = algebraMap Dual Dual (coeffMap 0) at e
    simpa only [mul_one, pow_two, map_zero] using e
  · intro h T _ _ x
    change square.lhs.run coeffMap (profile.restrict (datum a b).evaluate) x =
      algebraMap Dual T (coeffMap 0)
    rw [test, pow_two, mul_mul_mul_comm, ← map_mul, h]
    simp only [map_zero, zero_mul]

/-- The raw Part II Law has the computed square as its condition on this example. -/
private theorem raw_square_iff (a b : Dual) : NativeSquareHolds a b ↔ b * b = 0 := by
  letI := coeffMap.toAlgebra
  let A := profile.restrict (datum a b).evaluate
  have h := square.compile_native_iff (reconstructed (k := ℤ) A profile.quantity_fixed) A
  rw [realize_eq A profile.quantity_fixed (typed_quantity a b)] at h
  change RawHolds A profile.quantity_fixed rawSquare ↔ _
  rw [raw_square_eq_native]
  exact h.symm.trans ((square.compile_holds_iff coeffMap A).trans (square_holds_iff a b))

private theorem epsilon_square : epsilon * epsilon = 0 :=
  TrivSqZeroExt.inr_mul_inr ℤ (1 : ℤ) 1

/-- The actual nullary scalar Law accepts the value one. -/
theorem nullary_one_accepted : nullaryLaw.Holds coeffMap (datum 1 epsilon).evaluate :=
  (nullary_holds_iff 1 epsilon).mpr rfl

/-- Changing only the nullary value fails its Law and rejects the canonical presentation. -/
theorem nullary_zero_rejected :
    ¬ nullaryLaw.Holds coeffMap (datum 0 epsilon).evaluate ∧
    NativeSquareHolds 0 epsilon ∧
    ¬ SemanticAdmissible declarations.presentation coeffMap (datum 0 epsilon).evaluate := by
  have bad : ¬ nullaryLaw.Holds coeffMap (datum 0 epsilon).evaluate :=
    fun h => zero_ne_one ((nullary_holds_iff 0 epsilon).mp h)
  refine ⟨bad, (raw_square_iff 0 epsilon).mpr epsilon_square, ?_⟩
  intro h
  exact bad (((declarations.semantic_iff coeffMap _).mp h).1.scalar (0 : Fin 1))

/-- A nonzero square-zero coefficient gives a linear quantity satisfying the raw Law. -/
theorem quantity_nilpotent_accepted : epsilon ≠ 0 ∧ NativeSquareHolds 1 epsilon := by
  refine ⟨?_, (raw_square_iff 1 epsilon).mpr epsilon_square⟩
  intro h
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg TrivSqZeroExt.snd h)

/-- Changing only the quantity coefficient to one fails the raw Law on input one. -/
theorem quantity_one_rejected :
    ¬ NativeSquareHolds 1 1 ∧ nullaryLaw.Holds coeffMap (datum 1 1).evaluate ∧
    ¬ SemanticAdmissible declarations.presentation coeffMap (datum 1 1).evaluate := by
  have bad : ¬ NativeSquareHolds 1 1 := by
    intro h
    exact one_ne_zero ((one_mul (1 : Dual)).symm.trans ((raw_square_iff 1 1).mp h))
  refine ⟨bad, (nullary_holds_iff 1 1).mpr rfl, ?_⟩
  intro h
  exact bad (((declarations.semantic_iff coeffMap _).mp h).1.native.2 (0 : Fin 1))

/-- The canonical presentation accepts the fixed-source and native scalar conditions together. -/
theorem scalar_laws_semantic_admissible :
    SemanticAdmissible declarations.presentation coeffMap (datum 1 epsilon).evaluate := by
  apply (declarations.semantic_iff coeffMap _).mpr
  refine ⟨⟨?_, ⟨fun i => i.elim0, fun i => i.1.elim0⟩, fun i => i.1.elim0,
    fun f => f.property.elim, fun _ _ _ i => (noFrame i).elim, fun i => i.1.val.elim0,
    ⟨fun i => i.1.property.elim, fun i => i.val.1.elim0, fun i => (noFrame i.val).elim⟩,
    fun _ => nullary_one_accepted, ⟨typed_quantity 1 epsilon, fun _ => quantity_nilpotent_accepted.2⟩,
    fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.2.val.elim0⟩,
    fun i => i.elim0, fun i => i.elim0⟩
  rw [coefficients_evaluate]
  exact datum_degree 1 epsilon

/-- The working coefficients and native typing pass the canonical assembly guard. -/
theorem scalar_laws_syntax_admissible :
    SyntaxAdmissible declarations.presentation coeffMap (datum 1 epsilon) Fin.elim0 :=
  (declarations.syntax_iff coeffMap _ _).mpr
    ⟨(declarations.semantic_iff coeffMap _).mp scalar_laws_semantic_admissible, fun i => i.elim0⟩

/-- A closed expression in the original rule system evaluates to the accepted independent record. -/
theorem scalar_laws_actual_rule_evaluates :
    ∃ v : SyntaxGroupoid (PolynomialRules.presentation declarations.presentation coeffMap),
      ((PolynomialRules.actualEvaluation declarations.presentation coeffMap).obj v).val =
        (datum 1 epsilon).evaluate := by
  let a : SyntaxObject declarations.presentation coeffMap :=
    ⟨datum 1 epsilon, Fin.elim0, scalar_laws_syntax_admissible⟩
  let e := PolynomialRules.candidateOfWritten declarations.presentation coeffMap
    (PolynomialRules.writeRecord declarations.presentation coeffMap a)
  exact ⟨⟨⟨⟨e⟩⟩⟩, congrArg Subtype.val
    (PolynomialRules.eval_written_normal declarations.presentation coeffMap a)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.ScalarLawExamples
