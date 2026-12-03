import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityGround
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityAgreement

/-! # The all-algebra theorem for an arbitrary original scalar AST in the shared declaration -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open SHIGURE.StackQuantities
open scoped TensorProduct
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {kind : Fin D.primitiveCount → Bool} {n : ℕ} {Γ : Fin n → Fin D.carrierCount}
variable (M : Model D kind k R)
variable {T : Type u} [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]

private theorem linear_at {p q} (f : LinearExpression (k := k) (Sorts D) Sets (signature D kind) p q)
    (v : T ⊗[R] p.interpret M.carriers) :
    (q.baseChangeIso M.carriers T).hom ((f.eval M.operators).baseChange T v) =
      f.eval (M.operators.baseChange T) ((p.baseChangeIso M.carriers T).hom v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a z =>
    have h := f.baseChangeIso_hom_tmul_one M.operators T z
    have hmul (w : p.interpret M.carriers) : a ⊗ₜ[R] w = a • ((1 : T) ⊗ₜ[R] w) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hmul]
    simp only [map_smul]
    exact congrArg (a • ·) h

omit [Algebra k T] [IsScalarTower k R T] in
private theorem tensor_at {p q : LinearInputType (Sorts.{u} D) Sets}
    (a : ExtendedInput (C := M.carriers) T p) (b : ExtendedInput (C := M.carriers) T q) :
    ((LinearInputType.tensor p q).baseChangeIso M.carriers T).hom
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R T
        (p.interpret M.carriers) (q.interpret M.carriers)).symm (a ⊗ₜ[T] b)) =
      (p.baseChangeIso M.carriers T).hom a ⊗ₜ[T] (q.baseChangeIso M.carriers T).hom b := by
  change (TensorProduct.congr (p.baseChangeIso M.carriers T).toLinearEquiv
    (q.baseChangeIso M.carriers T).toLinearEquiv)
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R T _ _)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R T _ _).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Extending the source model identifies evaluation of the original module input with
ordinary evaluation in the test-algebra model, for arbitrary non-pure input tuples. -/
theorem input_at {p} (t : ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) p)
    (v : ActualLawInput M.carriers (inputs Γ) T) :
    (p.baseChangeIso M.carriers T).hom (t.eval M.operators M.setOps T v) =
      groundInput (M.operators.baseChange T) v.2 t := by
  induction t with
  | «variable» i => rfl
  | scalar a =>
    change (TensorProduct.AlgebraTensorModule.rid R T T) ((1 : T) ⊗ₜ[R] algebraMap k R a) = algebraMap k T a
    simp [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, IsScalarTower.algebraMap_apply k R T]
  | @setGenerator j _ => exact PEmpty.elim j
  | @linear _ q f t ht =>
    change (q.baseChangeIso M.carriers T).hom
        ((f.eval M.operators).baseChange T (t.eval M.operators M.setOps T v)) =
      f.eval (M.operators.baseChange T) (groundInput (M.operators.baseChange T) v.2 t)
    exact (linear_at M f (t.eval M.operators M.setOps T v)).trans
      (congrArg (f.eval (M.operators.baseChange T)) ht)
  | @tensor p q t w ht hw =>
    change ((LinearInputType.tensor p q).baseChangeIso M.carriers T).hom
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R T
          (p.interpret M.carriers) (q.interpret M.carriers)).symm
          (t.eval M.operators M.setOps T v ⊗ₜ[T] w.eval M.operators M.setOps T v)) =
      groundInput (M.operators.baseChange T) v.2 t ⊗ₜ[T] groundInput (M.operators.baseChange T) v.2 w
    exact (tensor_at M (t.eval M.operators M.setOps T v) (w.eval M.operators M.setOps T v)).trans
      (congrArg₂ (fun x y => x ⊗ₜ[T] y) ht hw)
  | @add p t w ht hw =>
    change (p.baseChangeIso M.carriers T).hom
        (t.eval M.operators M.setOps T v + w.eval M.operators M.setOps T v) =
      groundInput (M.operators.baseChange T) v.2 t + groundInput (M.operators.baseChange T) v.2 w
    exact (map_add (p.baseChangeIso M.carriers T).hom.hom
      (t.eval M.operators M.setOps T v) (w.eval M.operators M.setOps T v)).trans
      (congrArg₂ (· + ·) ht hw)

omit [Algebra k T] [IsScalarTower k R T] in
private theorem extended_smul (q : (quantities D k kind).Quantity) (a : T)
    (w : ExtendedInput (C := M.carriers) T ((quantities D k kind).type q).generators) :
    extendedQuantity M.operators (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) q (a • w) =
      a * extendedQuantity M.operators (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) q w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r z =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    exact mul_assoc _ _ _
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]

/-- The actual original quantity in the test-algebra model, as a linear form on its tensor generators. -/
def valueAt (p : Component D kind) :
    (domain D (D.input p.val.1)).interpret (M.carriers.baseChange T) →ₗ[T] T where
  toFun z := extendedQuantity M.operators (quantities D k kind) T ((Algebra.linearMap R T).comp M.values)
    ⟨p⟩ (((domain D (D.input p.val.1)).baseChangeIso M.carriers T).inv z)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by rw [map_smul, extended_smul]; rfl

/-- Direct identification with the genuine Part II scalar evaluator, using the original point and module terms. -/
theorem scalar_at (e : ScalarLawTerm setSignature (inputs Γ) (quantities D k kind))
    (v : ActualLawInput M.carriers (inputs Γ) T) :
    e.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v =
      groundScalar (M.operators.baseChange T) (valueAt M) v.2 e := by
  induction e with
  | scalar a => exact (IsScalarTower.algebraMap_apply k R T a).symm
  | quantity p t =>
    change extendedQuantity M.operators _ T _ p _ = (valueAt M) p.down _
    rw [← input_at M t v]
    change _ = extendedQuantity _ _ T _ p (((domain D (D.input p.down.val.1)).baseChangeIso M.carriers T).inv
      (((domain D (D.input p.down.val.1)).baseChangeIso M.carriers T).hom _))
    rw [CategoryTheory.Iso.hom_inv_id_apply]
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

/-- Native evaluation is preserved by normalization on every coefficient algebra and the whole variable module. -/
theorem normalize_eval (e : ScalarLawTerm setSignature (inputs Γ) (quantities D k kind))
    (v : ActualLawInput M.carriers (inputs Γ) T) :
    (normalize e).native.eval M.operators M.setOps (quantities D k kind) T
        ((Algebra.linearMap R T).comp M.values) v =
      e.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v := by
  rw [scalar_at M, scalar_at M, Source.native_ground, normalize_ground]

/-- The final scalar law of the canonical diagram assembly and the actual original
Part II AST are equivalent on all input modules and all coefficient extensions. -/
theorem NativeLaw.compile_native_iff (l : NativeLaw D k kind) (A : SemanticData D R) :
    l.declared.compile.Holds (algebraMap k R) (M.realize A) ↔
      ∀ (T : Type u) [CommRing T] [Algebra R T] (v : ActualLawInput M.carriers (inputs l.ctx) T),
        l.lhs.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v =
        l.rhs.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v := by
  rw [l.declared.compile_native_iff]
  constructor
  · intro h T _ _ v
    letI : Algebra k T := ((algebraMap R T).comp (algebraMap k R)).toAlgebra
    letI : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq' rfl
    exact (normalize_eval M l.lhs v).symm.trans ((h T v).trans (normalize_eval M l.rhs v))
  · intro h T _ _ v
    letI : Algebra k T := ((algebraMap R T).comp (algebraMap k R)).toAlgebra
    letI : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq' rfl
    exact (normalize_eval M l.lhs v).trans ((h T v).trans (normalize_eval M l.rhs v).symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
