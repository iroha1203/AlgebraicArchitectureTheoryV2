import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityEvaluation
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The actual native module and quantity model on its original arity

Each operand is converted by the inverse of its base-changed module basis.
The ordered tensor is built after this conversion. A binary operation on two
rank-one modules therefore still takes two original vectors and acts on a
rank-one tensor, without any identification with a rank-two module.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open SHIGURE.StackQuantities SHIGURE.SemanticChanges
open scoped TensorProduct BigOperators
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {kind : Fin D.primitiveCount → Bool}

/-- The source carrier, its finite free bases, its ordinary operations and its
genuine quantity-module point. These are independent of every particular Law. -/
structure Model (D : DiagramSignature) (kind : Fin D.primitiveCount → Bool)
    (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] where
  carriers : AffineCarriers R (Sorts.{u} D) Sets
  basis (s : Fin D.carrierCount) : Module.Basis (Fin (D.rank s)) R ((moduleSort D s).interpret carriers)
  operators : PrimitiveLinearInterpretation carriers (signature D kind)
  values : QuantityCandidate operators (quantities D k kind) R
  fixed (f : Fin D.primitiveCount) : kind f = true → D.fixedSort (D.output f)

namespace Model
variable (M : Model D kind k R)
variable {T : Type u} [CommRing T] [Algebra R T]

/-- The actual context tuple, with all coordinates free in every module slot. -/
def assignment {n : ℕ} {Γ : Fin n → Fin D.carrierCount} (x : ∀ i, Fin (D.rank (Γ i)) → T) :
    ActualLawInput M.carriers (inputs Γ) T :=
  (fun i => Fin.elim0 i, fun i => ((M.basis (Γ i)).baseChange T).equivFun.symm (x i))

/-- Reconstruction is a bijection onto the whole native input, including the empty context. -/
theorem assignment_bijective {n : ℕ} (Γ : Fin n → Fin D.carrierCount) :
    Function.Bijective (fun x : ∀ i, Fin (D.rank (Γ i)) → T => M.assignment x) := by
  constructor
  · intro x y h
    funext i
    exact ((M.basis (Γ i)).baseChange T).equivFun.symm.injective (congrFun (congrArg Prod.snd h) i)
  · intro v
    refine ⟨fun i => ((M.basis (Γ i)).baseChange T).equivFun (v.2 i), Prod.ext ?_ ?_⟩
    · funext i
      exact Fin.elim0 i
    · funext i
      exact ((M.basis (Γ i)).baseChange T).equivFun.symm_apply_apply _

/-- There are no extra set symbols in the module-only declared signature. -/
def setOps : PrimitiveSetInterpretation M.carriers setSignature where
  map p := PEmpty.elim p

/-- The pure ordered tensor of an arbitrary tuple of actual native module values. -/
def bundle : {n : ℕ} → (a : Fin n → Fin D.carrierCount) →
    (∀ i, ExtendedInput (C := M.carriers) T (moduleSort D (a i))) →
    ExtendedInput (C := M.carriers) T (domain D a)
  | 0, _, _ => 1 ⊗ₜ[R] (1 : R)
  | n + 1, a, y =>
    (TensorProduct.AlgebraTensorModule.distribBaseChange R T
      ((moduleSort D (a 0)).interpret M.carriers) ((domain D (fun i : Fin n => a i.succ)).interpret M.carriers)).symm
      (y 0 ⊗ₜ[T] bundle (fun i : Fin n => a i.succ) (fun i => y i.succ))

/-- The original tensor syntax is evaluated at the actual operand values, in declaration order. -/
theorem tuple_eval {n : ℕ} {Γ : Fin n → Fin D.carrierCount} (v : ActualLawInput M.carriers (inputs Γ) T)
    {d : ℕ} (a : Fin d → Fin D.carrierCount) (ts : ∀ i,
      ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) (moduleSort D (a i))) :
    (tuple a ts).eval M.operators M.setOps T v = M.bundle a (fun i => (ts i).eval M.operators M.setOps T v) := by
  induction d with
  | zero => simp only [tuple, ModuleInputTerm.eval, map_one, bundle]
  | succ d ih =>
    let tail (i : Fin d) := a i.succ
    let combine := (TensorProduct.AlgebraTensorModule.distribBaseChange R T
      ((moduleSort D (a 0)).interpret M.carriers) ((domain D tail).interpret M.carriers)).symm
    change combine ((ts 0).eval M.operators M.setOps T v ⊗ₜ[T]
        (tuple tail (fun i => ts i.succ)).eval M.operators M.setOps T v) =
      combine ((ts 0).eval M.operators M.setOps T v ⊗ₜ[T]
        M.bundle tail (fun i => (ts i.succ).eval M.operators M.setOps T v))
    rw [ih]

/-- Read one named component from the true native ordinary operator or quantity. -/
def value (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f))) (x : D.InputCoordinate f → T) : T :=
  let y i := ((M.basis (D.input f i)).baseChange T).equivFun.symm (fun r => x ⟨i, r⟩)
  if h : kind f = true then
    let q : (quantities D k kind).Quantity := ⟨⟨⟨f, j⟩, h, M.fixed f h⟩⟩
    extendedQuantity M.operators (quantities D k kind) T ((Algebra.linearMap R T).comp M.values)
      q (M.bundle (D.input f) y)
  else
    let p : (signature.{u} D kind).Symbol := ⟨⟨f, Bool.eq_false_iff.mpr h⟩⟩
    ((M.basis (D.output f)).baseChange T).equivFun
      ((M.operators.map p).baseChange T (M.bundle (D.input f) y)) j

/-- Extracting a coordinate of a base-changed module element commutes with every algebra map. -/
private theorem coordinate_map {U : Type u} [CommRing U] [Algebra R U]
    (g : T →ₐ[R] U) {E : Type u} [AddCommGroup E] [Module R E]
    {I : Type} (b : Module.Basis I R E) (v : T ⊗[R] E) (j : I) :
    g ((b.baseChange T).repr v j) = (b.baseChange U).repr (mapExtended g v) j := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    change g ((b.baseChange T).repr (a ⊗ₜ[R] w) j) = (b.baseChange U).repr (g a ⊗ₜ[R] w) j
    simp only [Module.Basis.baseChange_repr_tmul, map_smul]
  | add a b ha hb => simpa only [map_add, Finsupp.add_apply] using congrArg₂ (· + ·) ha hb

private theorem assignment_map {U : Type u} [CommRing U] [Algebra R U]
    (g : T →ₐ[R] U) {n : ℕ} {Γ : Fin n → Fin D.carrierCount} (x : ∀ i, Fin (D.rank (Γ i)) → T) :
    ((M.assignment x).1, fun i => mapExtended g ((M.assignment x).2 i)) =
      M.assignment (fun i j => g (x i j)) := by
  apply Prod.ext
  · funext i
    exact Fin.elim0 i
  · funext i
    apply ((M.basis (Γ i)).baseChange U).equivFun.injective
    funext j
    change ((M.basis (Γ i)).baseChange U).repr (mapExtended g _) j = _
    rw [← coordinate_map]
    change g (((M.basis (Γ i)).baseChange T).equivFun (((M.basis (Γ i)).baseChange T).equivFun.symm (x i)) j) =
      ((M.basis (Γ i)).baseChange U).equivFun (((M.basis (Γ i)).baseChange U).equivFun.symm _) j
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Pointwise naturality follows from actual native term evaluation on the identity argument tuple. -/
private theorem value_natural {U : Type u} [CommRing U] [Algebra R U] (g : T →ₐ[R] U)
    (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f))) (x : D.InputCoordinate f → T) :
    g (M.value f j x) = M.value f j (fun i => g (x i)) := by
  let args : ∀ i, ModuleInputTerm (k := k) (σ := signature D kind) setSignature
      (inputs (D.input f)) (moduleSort D (D.input f i)) := fun i =>
    ModuleInputTerm.variable (k := k) (σ := signature D kind) (τ := setSignature) (V := inputs (D.input f)) i
  let term := tuple (D.input f) args
  let y : D.InputCoordinate f → U := fun i => g (x i)
  let v := M.assignment (Γ := D.input f) (fun i j => x ⟨i, j⟩)
  let w := M.assignment (Γ := D.input f) (fun i j => y ⟨i, j⟩)
  have input_map : (v.1, fun i => mapExtended g (v.2 i)) = w :=
    M.assignment_map (Γ := D.input f) g (fun i j => x ⟨i, j⟩)
  have tuples (V : Type u) [CommRing V] [Algebra R V] (z : D.InputCoordinate f → V) :
      term.eval M.operators M.setOps V (M.assignment (Γ := D.input f) (fun i j => z ⟨i, j⟩)) =
        M.bundle (D.input f) (fun i => ((M.basis (D.input f i)).baseChange V).equivFun.symm (fun j => z ⟨i, j⟩)) :=
    M.tuple_eval _ _ _
  have eval_v := tuples T x
  have eval_w := tuples U y
  change term.eval M.operators M.setOps T v = _ at eval_v
  change term.eval M.operators M.setOps U w = _ at eval_w
  by_cases h : kind f = true
  · let q : (quantities D k kind).Quantity := ⟨⟨⟨f, j⟩, h, M.fixed f h⟩⟩
    let a : ScalarLawTerm setSignature (inputs (D.input f)) (quantities D k kind) := .quantity q term
    have eval_quantity (V : Type u) [CommRing V] [Algebra R V]
        (p : QuantityCandidate M.operators (quantities D k kind) V)
        (input : ActualLawInput M.carriers (inputs (D.input f)) V) :
        a.eval M.operators M.setOps (quantities D k kind) V p input =
          extendedQuantity M.operators (quantities D k kind) V p q (term.eval M.operators M.setOps V input) := rfl
    have map_agrees : g.toLinearMap.comp ((Algebra.linearMap R T).comp M.values) =
        (Algebra.linearMap R U).comp M.values := by
      apply LinearMap.ext
      intro z
      exact g.commutes (M.values z)
    have H := a.eval_map M.operators M.setOps (quantities D k kind) g ((Algebra.linearMap R T).comp M.values) v
    rw [input_map, eval_quantity T, eval_quantity U, eval_v, eval_w, map_agrees] at H
    simpa only [value, dif_pos h] using H
  · let o : (signature.{u} D kind).Symbol := ⟨⟨f, Bool.eq_false_iff.mpr h⟩⟩
    let a : ModuleInputTerm (k := k) (σ := signature D kind) setSignature
        (inputs (D.input f)) (moduleSort D (D.output f)) := .linear (.primitive o) term
    have eval_operator (V : Type u) [CommRing V] [Algebra R V]
        (input : ActualLawInput M.carriers (inputs (D.input f)) V) :
        a.eval M.operators M.setOps V input =
          (M.operators.map o).baseChange V (term.eval M.operators M.setOps V input) := rfl
    have H := a.eval_map M.operators M.setOps g v
    rw [input_map] at H
    have C := (coordinate_map g (M.basis (D.output f)) (a.eval M.operators M.setOps T v) j).trans
      (congrArg (fun s => ((M.basis (D.output f)).baseChange U).repr s j) H)
    rw [eval_operator T, eval_operator U, eval_v, eval_w] at C
    simpa only [value, dif_neg h, Module.Basis.equivFun_apply] using C

/-- The diagram of the native model on the identical primitive indices and arities. -/
def realize (A : SemanticData D R) : SemanticData D R :=
  { A with primitive := fun f j => { run := M.value f j, natural := fun g x => M.value_natural g f j x } }

end Model
end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
