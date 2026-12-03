import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityNormalization
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityModel

/-! # Evaluation of finite sums of pure source inputs in an actual module model -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open SHIGURE.StackQuantities
open scoped TensorProduct
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {kind : Fin D.primitiveCount → Bool} {n : ℕ} {Γ : Fin n → Fin D.carrierCount}
variable {C : AffineCarriers R (Sorts.{u} D) Sets} (ops : PrimitiveLinearInterpretation C (signature D kind))

/-- Evaluate a tensor of declared operands over the ordinary coefficient module. -/
def groundBundle (C : AffineCarriers R (Sorts.{u} D) Sets) :
    {d : ℕ} → (a : Fin d → Fin D.carrierCount) →
    (∀ i, (moduleSort D (a i)).interpret C) → (domain D a).interpret C
  | 0, _, _ => (1 : R)
  | d + 1, a, x => x 0 ⊗ₜ[R] groundBundle C (fun i : Fin d => a i.succ) (fun i => x i.succ)

/-- Interpret source vectors in the original carrier without any scalar extension. -/
def Word.ground (x : ∀ i, (moduleSort D (Γ i)).interpret C) :
    ∀ {s}, Word D k kind Γ s → (moduleSort D s).interpret C
  | _, .var i => x i
  | _, .app o args => ops.map ⟨o⟩ (groundBundle C (D.input o.val) (fun i => (args i).ground x))
  | _, .zero _ => 0
  | _, .plus a b => a.ground x + b.ground x
  | _, .scale a b => algebraMap k R a • b.ground x

variable (x : ∀ i, (moduleSort D (Γ i)).interpret C)

/-- Interpret one tagged pure element of any intermediate sum or tensor type. -/
def atomValue : ∀ {p}, Pure D k kind Γ p → p.interpret C
  | .scalar, _ => (1 : R)
  | .module _, a => a.ground ops x
  | .freeSet j, _ => PEmpty.elim j
  | .sum _ _, a => by
      classical
      exact DFinsupp.single a.1 (atomValue a.2)
  | .tensor _ _, a => atomValue a.1 ⊗ₜ[R] atomValue a.2

/-- Evaluate a finite weighted sum. -/
def weighted {I : Type v} {E : Type u} [AddCommGroup E] [Module R E]
    (val : I → E) (xs : List (k × I)) : E :=
  (xs.map (fun a => algebraMap k R a.1 • val a.2)).sum

/-- Evaluating a single element with unit coefficient returns that element. -/
private theorem weighted_unit {I : Type v} {E : Type u} [AddCommGroup E] [Module R E]
    (val : I → E) (a : I) :
    weighted (R := R) val [((1 : k), a)] = val a := by
  simp [weighted]

private theorem weighted_smul {I : Type v} {E : Type u} [AddCommGroup E] [Module R E]
    (val : I → E) (xs : List (k × I)) (r : k) :
    weighted (R := R) val (xs.map (fun a => (r * a.1, a.2))) =
      algebraMap k R r • weighted (R := R) val xs := by
  induction xs with
  | nil => simp [weighted]
  | cons a xs ih => simpa only [weighted, List.map_cons, List.sum_cons, map_mul, mul_smul, smul_add]
      using congrArg (fun t => algebraMap k R r • (algebraMap k R a.1 • val a.2) + t) ih

private theorem weighted_add {I : Type v} {E : Type u} [AddCommGroup E] [Module R E]
    (val : I → E) (a b : List (k × I)) :
    weighted (R := R) val (a ++ b) = weighted (R := R) val a + weighted (R := R) val b := by
  simp [weighted]

private theorem weighted_bind {I J : Type v} {E : Type u} [AddCommGroup E] [Module R E]
    (val : J → E) (xs : List (k × I)) (g : I → List (k × J)) :
    weighted (R := R) val (xs.flatMap (fun a => (g a.2).map (fun b => (a.1 * b.1, b.2)))) =
      weighted (R := R) (fun a => weighted (R := R) val (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, weighted_add, weighted_smul, ih]; rfl

private theorem weighted_linear {I : Type v} {E F : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] (g : E →ₗ[R] F) (val : I → E) (xs : List (k × I)) :
    weighted (R := R) (fun a => g (val a)) xs = g (weighted (R := R) val xs) := by
  simp [weighted, map_list_sum, List.map_map, Function.comp_def]

private theorem weighted_tensor {I J : Type v} {E F : Type u}
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (e : I → E) (f : J → F) (a : List (k × I)) (b : List (k × J)) :
    weighted (R := R) (fun p : I × J => e p.1 ⊗ₜ[R] f p.2)
      (a.flatMap (fun i => b.map (fun j => (i.1 * j.1, (i.2, j.2))))) =
      weighted (R := R) e a ⊗ₜ[R] weighted (R := R) f b := by
  have first (i : k × I) :
      weighted (R := R) (fun p : I × J => e p.1 ⊗ₜ[R] f p.2)
        (b.map (fun j => (i.1 * j.1, (i.2, j.2)))) =
      (algebraMap k R i.1 • e i.2) ⊗ₜ[R] weighted (R := R) f b := by
    calc
      _ = weighted (R := R) (fun j => e i.2 ⊗ₜ[R] f j)
          (b.map (fun j => (i.1 * j.1, j.2))) := by
        simp only [weighted, List.map_map, Function.comp_def]
      _ = algebraMap k R i.1 • weighted (R := R) (fun j => e i.2 ⊗ₜ[R] f j) b :=
        weighted_smul (fun j => e i.2 ⊗ₜ[R] f j) b i.1
      _ = _ := by
        have linear := weighted_linear (TensorProduct.mk R E F (e i.2)) f b
        change weighted (R := R) (fun j => e i.2 ⊗ₜ[R] f j) b =
          e i.2 ⊗ₜ[R] weighted (R := R) f b at linear
        rw [linear, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  induction a with
  | nil => simp [weighted]
  | cons i a ih =>
    rw [List.flatMap_cons, weighted_add, first, ih]
    exact (TensorProduct.add_tmul (algebraMap k R i.1 • e i.2)
      (weighted (R := R) e a) (weighted (R := R) f b)).symm

/-- Tensor basis slots unpack to the original vectors even for the unit arity. -/
theorem operands_value {d : ℕ} (a : Fin d → Fin D.carrierCount)
    (z : Pure D k kind Γ (domain D a)) :
    groundBundle C a (fun i => (operands a z i).ground ops x) = atomValue ops x z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (operands a z 0).ground ops x ⊗ₜ[R]
        groundBundle C (fun i : Fin d => a i.succ) (fun i => (operands a z i.succ).ground ops x) =
      z.1.ground ops x ⊗ₜ[R] atomValue ops x z.2
    simp only [operands, Fin.cons_zero, Fin.cons_succ]
    exact congrArg (z.1.ground ops x ⊗ₜ[R] ·) (ih (fun i : Fin d => a i.succ) z.2)

/-- Proof of the genuine linear semantics for every source linear-expression constructor. -/
theorem applyLinear_value {p q} (f : LinearExpression (k := k) (Sorts D) Sets (signature D kind) p q)
    (a : Pure D k kind Γ p) :
    weighted (R := R) (atomValue ops x) (applyLinear f a) = f.eval ops (atomValue ops x a) := by
  induction f with
  | primitive o =>
    change weighted (R := R) (atomValue (k := k) ops x (p := moduleSort D (D.output o.down.val)))
        [((1 : k), Word.app o.down (operands (D.input o.down.val) a))] =
      ops.map o (atomValue ops x a)
    rw [weighted_unit]
    exact congrArg (ops.map o) (operands_value ops x (D.input o.down.val) a)
  | identity _ => exact weighted_unit (atomValue ops x) a
  | zero _ _ => rfl
  | compose f g hf hg =>
    change weighted (R := R) (atomValue ops x) ((applyLinear f a).flatMap
        (fun i => (applyLinear g i.2).map (fun j => (i.1 * j.1, j.2)))) =
      g.eval ops (f.eval ops (atomValue ops x a))
    refine (weighted_bind (atomValue ops x) (applyLinear f a) (applyLinear g)).trans ?_
    simp only [hg]
    exact (weighted_linear (g.eval ops) (atomValue ops x) (applyLinear f a)).trans
      (congrArg (g.eval ops) (hf a))
  | add f g hf hg =>
    change weighted (R := R) (atomValue ops x) (applyLinear f a ++ applyLinear g a) =
      f.eval ops (atomValue ops x a) + g.eval ops (atomValue ops x a)
    exact (weighted_add (atomValue ops x) _ _).trans (congrArg₂ (· + ·) (hf a) (hg a))
  | scale r f hf =>
    change weighted (R := R) (atomValue ops x) ((applyLinear f a).map
        (fun b => (r * b.1, b.2))) = algebraMap k R r • f.eval ops (atomValue ops x a)
    exact (weighted_smul (atomValue ops x) _ r).trans (congrArg (algebraMap k R r • ·) (hf a))
  | tensor f g hf hg =>
    change weighted (R := R) (fun p => atomValue ops x p.1 ⊗ₜ[R] atomValue ops x p.2)
        (Expansion.tensor (applyLinear f a.1) (applyLinear g a.2)) =
      TensorProduct.map (f.eval ops) (g.eval ops) (atomValue ops x a.1 ⊗ₜ[R] atomValue ops x a.2)
    refine (weighted_tensor (atomValue ops x) (atomValue ops x)
      (applyLinear f a.1) (applyLinear g a.2)).trans ?_
    rw [hf a.1, hg a.2, TensorProduct.map_tmul]
  | «include» I p i =>
    classical
    change weighted (R := R) (atomValue (k := k) ops x (p := .sum I p))
        [((1 : k), ⟨i, a⟩)] =
      DFinsupp.lsingle (R := R) (M := fun j => (p j).interpret C) i
        (atomValue ops x (p := p i) a)
    rewrite [weighted_unit]
    rfl
  | sumMap _ _ _ fs ih =>
    classical
    change weighted (R := R) (atomValue ops x) (applyLinear (fs a.1) a.2) =
      DFinsupp.lsum R (fun i => (fs i).eval ops) (DFinsupp.single a.1 (atomValue ops x a.2))
    exact (ih a.1 a.2).trans
      (DFinsupp.lsum_single (S := R) (fun i => (fs i).eval ops) a.1 (atomValue ops x a.2)).symm
  | swap p q =>
    change weighted (R := R) (atomValue (k := k) ops x (p := .tensor q p))
      [((1 : k), (a.2, a.1))] = _
    rewrite [weighted_unit]
    rfl
  | associate p q r =>
    change weighted (R := R) (atomValue (k := k) ops x (p := .tensor p (.tensor q r)))
      [((1 : k), (a.1.1, (a.1.2, a.2)))] = _
    rewrite [weighted_unit]
    rfl
  | associateInv p q r =>
    change weighted (R := R) (atomValue (k := k) ops x (p := .tensor (.tensor p q) r))
      [((1 : k), ((a.1, a.2.1), a.2.2))] = _
    rewrite [weighted_unit]
    rfl

/-- Ordinary native module evaluation before scalar extension. -/
def groundInput : ∀ {p}, ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) p →
    p.interpret C
  | _, .variable i => x i
  | _, .scalar a => algebraMap k R a
  | .freeSet j, .setGenerator _ => PEmpty.elim j
  | _, .linear f a => f.eval ops (groundInput a)
  | _, .tensor a b => groundInput a ⊗ₜ[R] groundInput b
  | _, .add a b => groundInput a + groundInput b

/-- The pure expansion is faithful for every actual native argument in this declared signature. -/
theorem expandInput_value {p} (t : ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) p) :
    weighted (R := R) (atomValue ops x) (expandInput t) = groundInput ops x t := by
  induction t with
  | «variable» i => simp [expandInput, Expansion.singleton, weighted, atomValue, Word.ground, groundInput]
  | scalar a => simp [expandInput, weighted, atomValue, groundInput, smul_eq_mul]
  | @setGenerator j t => exact PEmpty.elim j
  | linear f a ha =>
    change weighted (R := R) (atomValue ops x) ((expandInput a).flatMap
        (fun i => (applyLinear f i.2).map (fun j => (i.1 * j.1, j.2)))) =
      f.eval ops (groundInput ops x a)
    refine (weighted_bind (atomValue ops x) (expandInput a) (applyLinear f)).trans ?_
    simp only [applyLinear_value]
    exact (weighted_linear (f.eval ops) (atomValue ops x) (expandInput a)).trans
      (congrArg (f.eval ops) ha)
  | tensor a b ha hb =>
    change weighted (R := R) (fun p => atomValue ops x p.1 ⊗ₜ[R] atomValue ops x p.2)
        (Expansion.tensor (expandInput a) (expandInput b)) =
      groundInput ops x a ⊗ₜ[R] groundInput ops x b
    exact (weighted_tensor (atomValue ops x) (atomValue ops x) (expandInput a) (expandInput b)).trans
      (congrArg₂ (fun s t => s ⊗ₜ[R] t) ha hb)
  | add a b ha hb =>
    change weighted (R := R) (atomValue ops x) (expandInput a ++ expandInput b) =
      groundInput ops x a + groundInput ops x b
    exact (weighted_add (atomValue ops x) _ _).trans (congrArg₂ (· + ·) ha hb)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open SHIGURE.StackQuantities
open scoped TensorProduct
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {kind : Fin D.primitiveCount → Bool} {n : ℕ} {Γ : Fin n → Fin D.carrierCount}
variable {C : AffineCarriers R (Sorts.{u} D) Sets} (ops : PrimitiveLinearInterpretation C (signature D kind))
variable (qv : ∀ i : Component D kind, (domain D (D.input i.val.1)).interpret C →ₗ[R] R)
variable (x : ∀ i, (moduleSort D (Γ i)).interpret C)

/-- Interpret the original scalar constructors directly in the unextended model. -/
def groundScalar : ScalarLawTerm setSignature (inputs Γ) (quantities D k kind) → R
  | .scalar a => algebraMap k R a
  | .quantity i a => qv i.down (groundInput ops x a)
  | .add a b => groundScalar a + groundScalar b
  | .mul a b => groundScalar a * groundScalar b
  | .neg a => -groundScalar a

/-- Direct interpretation of the normalized scalar words in the same carrier and quantity model. -/
def Source.ground : Source D k kind Γ → R
  | .scalar a => algebraMap k R a
  | .quantity p args => qv p (groundBundle C (D.input p.val.1) (fun i => (args i).ground ops x))
  | .add a b => a.ground + b.ground
  | .mul a b => a.ground * b.ground
  | .neg a => -a.ground

private theorem quantityExpansion_value (p : Component D kind)
    (xs : Expansion (k := k) (kind := kind) (Γ := Γ) (domain D (D.input p.val.1))) :
    (quantityExpansion p xs).ground ops qv x =
      qv p (weighted (R := R) (atomValue ops x) xs) := by
  induction xs with
  | nil => simp [quantityExpansion, Source.ground, weighted]
  | cons a xs ih =>
    simp only [quantityExpansion, List.foldr_cons, Source.ground, operands_value, weighted, List.map_cons,
      List.sum_cons, map_add, map_smul, smul_eq_mul] at ih ⊢
    rw [ih]

/-- Faithfulness of normalization on arbitrary original scalar syntax, with the actual named linear quantities. -/
theorem normalize_ground (e : ScalarLawTerm setSignature (inputs Γ) (quantities D k kind)) :
    (normalize e).ground ops qv x = groundScalar ops qv x e := by
  induction e with
  | scalar _ => rfl
  | quantity q arg => rw [normalize, quantityExpansion_value, expandInput_value]; rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

private theorem tuple_ground {d : ℕ} (a : Fin d → Fin D.carrierCount) (ts : ∀ i,
      ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) (moduleSort D (a i))) :
    groundInput ops x (tuple a ts) = groundBundle C a (fun i => groundInput ops x (ts i)) := by
  induction d with
  | zero =>
    change algebraMap k R (1 : k) = (1 : R)
    exact map_one (algebraMap k R)
  | succ d ih =>
    change groundInput ops x (ts 0) ⊗ₜ[R] _ = _
    rw [ih]
    rfl

private theorem Word.native_ground {s} (w : Word D k kind Γ s) :
    groundInput ops x w.native = w.ground ops x := by
  induction w with
  | var i => rfl
  | app f args ih =>
    change ops.map ⟨f⟩ (groundInput ops x (tuple (D.input f.val) (fun i => (args i).native))) =
      ops.map ⟨f⟩ (groundBundle C (D.input f.val) (fun i => (args i).ground ops x))
    exact congrArg (ops.map ⟨f⟩) ((tuple_ground ops x (D.input f.val) _).trans
      (congrArg (groundBundle C (D.input f.val)) (funext ih)))
  | zero s => simp [Word.native, groundInput, LinearExpression.eval, Word.ground]
  | plus a b ha hb => exact congrArg₂ (· + ·) ha hb
  | scale a t ht =>
    change (algebraMap k R a) • groundInput ops x t.native = (algebraMap k R a) • t.ground ops x
    exact congrArg (algebraMap k R a • ·) ht

/-- Rewriting a normal form in the native syntax preserves its grounded value. -/
theorem Source.native_ground (e : Source D k kind Γ) :
    groundScalar ops qv x e.native = e.ground ops qv x := by
  induction e with
  | scalar _ => rfl
  | quantity p args => simp only [Source.native, groundScalar, tuple_ground, Word.native_ground, Source.ground]
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
