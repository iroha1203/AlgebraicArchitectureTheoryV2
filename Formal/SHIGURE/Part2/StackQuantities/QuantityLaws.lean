import Formal.SHIGURE.Part2.StackQuantities.PrimitiveTypes
import Formal.SHIGURE.Part2.StackQuantities.ResidualExamples
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Written scalar Laws and all-coefficient residuals (Definition 6.9)

Implementation notes: `UniversallyHolds` quantifies over coefficient algebras
and actual inputs. It is defined before, and does not mention, residual ideals.
The residual construction separately uses every finite formal combination of
generators and every monomial coefficient. In particular evaluation only on
basis vectors is never substituted for universal satisfaction.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct BigOperators Classical

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S J : Type u} {σ : PrimitiveLinearSignature S J}

/-- Primitive finite-arity maps between the set carriers in Definition 6.9. -/
structure PrimitiveSetSignature (J : Type u) where
  Symbol : Type u
  arity : Symbol → ℕ
  input (o : Symbol) : Fin (arity o) → J
  output : Symbol → J

/-- A finite tuple of Law inputs; the subset restricts the set inputs only.
Module inputs always range over the whole interpreted module. -/
structure LawInputs (S J : Type u) where
  moduleArity : ℕ
  moduleType : Fin moduleArity → LinearInputType S J
  setArity : ℕ
  setType : Fin setArity → J

/-- Primitive set maps have an interpretation independent of quantities. -/
structure PrimitiveSetInterpretation (C : AffineCarriers R S J)
    (τ : PrimitiveSetSignature J) where
  map (o : τ.Symbol) : (∀ i, C.setCarrier (τ.input o i)) → C.setCarrier (τ.output o)

/-- Typed set terms are built from variables and primitive set operations. -/
inductive SetInputTerm (τ : PrimitiveSetSignature J)
    (V : LawInputs S J) : J → Type u
  | variable (i : Fin V.setArity) : SetInputTerm τ V (V.setType i)
  | primitive (o : τ.Symbol) (args : ∀ i, SetInputTerm τ V (τ.input o i)) :
      SetInputTerm τ V (τ.output o)

/-- Typed module terms preserve primitive operations, designated sections,
linear expressions and repeated variables as written in Definition 6.9. -/
inductive ModuleInputTerm (k : Type u) {S J : Type u}
    (σ : PrimitiveLinearSignature S J) (τ : PrimitiveSetSignature J)
    (V : LawInputs S J) : LinearInputType S J → Type (u + 1)
  | variable (i : Fin V.moduleArity) : ModuleInputTerm (k := k) (σ := σ) τ V (V.moduleType i)
  | scalar (a : k) : ModuleInputTerm (k := k) (σ := σ) τ V .scalar
  | setGenerator {j} : SetInputTerm τ V j → ModuleInputTerm (k := k) (σ := σ) τ V (.freeSet j)
  | linear {p q} : LinearExpression (k := k) S J σ p q →
      ModuleInputTerm (k := k) (σ := σ) τ V p → ModuleInputTerm (k := k) (σ := σ) τ V q
  | tensor {p q} : ModuleInputTerm (k := k) (σ := σ) τ V p → ModuleInputTerm (k := k) (σ := σ) τ V q →
      ModuleInputTerm (k := k) (σ := σ) τ V (.tensor p q)
  | add {p} : ModuleInputTerm (k := k) (σ := σ) τ V p → ModuleInputTerm (k := k) (σ := σ) τ V p → ModuleInputTerm (k := k) (σ := σ) τ V p

/-- A small family of quantity types; there is no finite-family assumption. -/
structure QuantitySignature (k S J : Type u) (σ : PrimitiveLinearSignature S J) where
  Quantity : Type u
  type : Quantity → QuantityType k S J σ

/-- Scalar Law expressions retain quantity application to the original
typed input term; scalar coefficients and ring operations are explicit syntax. -/
inductive ScalarLawTerm (τ : PrimitiveSetSignature J)
    (V : LawInputs S J) (Q : QuantitySignature k S J σ) : Type (u + 1)
  | scalar (a : k)
  | quantity (q : Q.Quantity) (arg : ModuleInputTerm (σ := σ) (k := k) τ V (Q.type q).generators)
  | add : ScalarLawTerm τ V Q → ScalarLawTerm τ V Q → ScalarLawTerm τ V Q
  | mul : ScalarLawTerm τ V Q → ScalarLawTerm τ V Q → ScalarLawTerm τ V Q
  | neg : ScalarLawTerm τ V Q → ScalarLawTerm τ V Q

/-- Definition 6.9: a small Law family, each with finitely many original inputs. -/
structure QuantityLawPresentation (C : AffineCarriers R S J)
    (τ : PrimitiveSetSignature J) (Q : QuantitySignature k S J σ) where
  Law : Type u
  inputs : Law → LawInputs S J
  allowedSets (l : Law) : Set (∀ i, C.setCarrier ((inputs l).setType i))
  left (l : Law) : ScalarLawTerm τ (inputs l) Q
  right (l : Law) : ScalarLawTerm τ (inputs l) Q

/-- The written Law syntax is fixed independently of a splitting chart.
Only the declared subset of set-valued inputs is interpreted on that chart. -/
structure WrittenQuantityLaws (τ : PrimitiveSetSignature J)
    (Q : QuantitySignature k S J σ) where
  Law : Type u
  inputs : Law → LawInputs S J
  left (l : Law) : ScalarLawTerm τ (inputs l) Q
  right (l : Law) : ScalarLawTerm τ (inputs l) Q

/-- Interpret the fixed syntax with its original allowed set inputs. -/
def WrittenQuantityLaws.instantiate (W : WrittenQuantityLaws τ Q)
    (C : AffineCarriers R S J)
    (allowed : ∀ l, Set (∀ i, C.setCarrier ((W.inputs l).setType i))) :
    QuantityLawPresentation C τ Q where
  Law := W.Law
  inputs := W.inputs
  allowedSets := allowed
  left := W.left
  right := W.right

variable {C : AffineCarriers R S J} (ops : PrimitiveLinearInterpretation C σ)
  {τ : PrimitiveSetSignature J} (setOps : PrimitiveSetInterpretation C τ)
  (Q : QuantitySignature k S J σ)

/-- The quantity module is the small direct sum of the original interpreted
types; `SymmetricAlgebra` receives this module, rather than formal names alone. -/
def quantityModule : ModuleCat.{u} R := ModuleCat.of R (Π₀ q : Q.Quantity, (Q.type q).module C ops)

/-- A candidate quantity model with values in any coefficient algebra. -/
abbrev QuantityCandidate (A : Type u) [CommRing A] [Algebra R A] :=
  quantityModule ops Q →ₗ[R] A

/-- The original input module after coefficient extension. -/
abbrev ExtendedInput (A : Type u) [CommRing A] [Algebra R A]
    (p : LinearInputType S J) := A ⊗[R] p.interpret C

/-- An actual local input is an allowed set tuple and a vector in each
whole scalar-extended module, without any selected generating family. -/
def ActualLawInput (C : AffineCarriers R S J) (V : LawInputs S J) (A : Type u) [CommRing A] [Algebra R A] :=
  (∀ i, C.setCarrier (V.setType i)) ×
    (∀ i, ExtendedInput (C := C) A (V.moduleType i))

/-- Evaluation API for the primitive set syntax on its original set inputs. -/
def SetInputTerm.eval {V : LawInputs S J} (e : SetInputTerm τ V j)
    (v : ∀ i, C.setCarrier (V.setType i)) : C.setCarrier j := by
  induction e with
  | «variable» i => exact v i
  | primitive o args ih => exact setOps.map o ih

/-- Evaluation API for module syntax uses extension of the original linear
maps and the canonical distributivity comparison for tensors. -/
def ModuleInputTerm.eval {V : LawInputs S J} {p : LinearInputType S J}
    (e : ModuleInputTerm (k := k) (σ := σ) τ V p)
    (A : Type u) [CommRing A] [Algebra R A] (v : ActualLawInput C V A) :
    ExtendedInput (C := C) A p := by
  classical
  induction e with
  | «variable» i => exact v.2 i
  | scalar a => exact 1 ⊗ₜ[R] algebraMap k R a
  | setGenerator t => exact 1 ⊗ₜ[R] Finsupp.single (t.eval setOps v.1) 1
  | linear f e ih => exact (f.eval ops).baseChange A ih
  | @tensor p q e f he hf =>
      exact (TensorProduct.AlgebraTensorModule.distribBaseChange R A
        (p.interpret C) (q.interpret C)).symm (he ⊗ₜ[A] hf)
  | add e f he hf => exact he + hf

/-- The original generators map into the corresponding summand of the
quantity module after imposing their written relations. -/
def quantityGenerator (q : Q.Quantity) :
    (Q.type q).generators.interpret C →ₗ[R] quantityModule ops Q :=
  by
    classical
    exact (DFinsupp.lsingle q).comp ((Q.type q).differential.eval ops).range.mkQ

/-- The original input lands in its declared summand after quotienting
by the written relation map. This is the projection API for `quantityGenerator`. -/
@[simp] theorem quantityGenerator_apply_same (i : Q.Quantity)
    (x : (Q.type i).generators.interpret C) :
    (show (Π₀ j : Q.Quantity, (Q.type j).module C ops) from quantityGenerator ops Q i x) i =
      ((Q.type i).differential.eval ops).range.mkQ x := by
  classical
  change (DFinsupp.single (β := fun j => (Q.type j).module C ops) i
    (((Q.type i).differential.eval ops).range.mkQ x)) i = _
  exact DFinsupp.single_eq_same

/-- Extension of a candidate quantity to a scalar-extended input. Its value
on a pure tensor is the coefficient times the original quantity value. -/
def extendedQuantity (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops Q A) (i : Q.Quantity) :
    ExtendedInput (C := C) A (Q.type i).generators →ₗ[R] A :=
  TensorProduct.lift ((LinearMap.mul R A).compl₂
    (q.comp (quantityGenerator ops Q i)))

/-- Independent scalar semantics, by recursion on primitive terms and ring
operations. This construction contains no residual coefficient predicate. -/
def ScalarLawTerm.eval (ops : PrimitiveLinearInterpretation C σ)
    (setOps : PrimitiveSetInterpretation C τ) (Q : QuantitySignature k S J σ) {V : LawInputs S J} (e : ScalarLawTerm τ V Q)
    (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops Q A) (v : ActualLawInput C V A) : A := by
  induction e with
  | scalar a => exact algebraMap R A (algebraMap k R a)
  | quantity i arg => exact extendedQuantity ops Q A q i (arg.eval ops setOps A v)
  | add e f he hf => exact he + hf
  | mul e f he hf => exact he * hf
  | neg e he => exact -he

/-- Change only the scalar coefficient of an extended input. -/
def mapExtended {A B M : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup M] [Module R M]
    (f : A →ₐ[R] B) : (A ⊗[R] M) →ₗ[R] (B ⊗[R] M) :=
  TensorProduct.map f.toLinearMap LinearMap.id

/-- Coefficient maps commute with extension of an original linear map. -/
private theorem mapExtended_linear {A B M N : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : A →ₐ[R] B) (g : M →ₗ[R] N)
    (x : A ⊗[R] M) :
    mapExtended f (g.baseChange A x) = g.baseChange B (mapExtended f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor comparison preserves changes of scalar coefficients. -/
private theorem mapExtended_tensor {A B M N : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : A →ₐ[R] B)
    (x : A ⊗[R] M) (y : A ⊗[R] N) :
    mapExtended f ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm
      (x ⊗ₜ[A] y)) =
    (TensorProduct.AlgebraTensorModule.distribBaseChange R B M N).symm
      (mapExtended f x ⊗ₜ[B] mapExtended f y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | tmul b y =>
          change f (b * a) ⊗ₜ[R] (x ⊗ₜ[R] y) = (f b * f a) ⊗ₜ[R] (x ⊗ₜ[R] y)
          rw [map_mul]
      | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

/-- Module-term semantics commutes with coefficient-algebra maps. -/
private theorem ModuleInputTerm.eval_map {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {V : LawInputs S J}
    {p : LinearInputType S J} (e : ModuleInputTerm (k := k) (σ := σ) τ V p)
    (v : ActualLawInput C V A) :
    mapExtended f (e.eval ops setOps A v) =
      e.eval ops setOps B (v.1, fun i => mapExtended f (v.2 i)) := by
  induction e with
  | «variable» i => rfl
  | scalar a =>
      change f 1 ⊗ₜ[R] algebraMap k R a = 1 ⊗ₜ[R] algebraMap k R a
      rw [map_one]
  | setGenerator t =>
      change f 1 ⊗ₜ[R] _ = 1 ⊗ₜ[R] _
      rw [map_one]
      rfl
  | linear g e he =>
      change mapExtended f ((g.eval ops).baseChange A (e.eval ops setOps A v)) =
        (g.eval ops).baseChange B (e.eval ops setOps B (v.1, fun i => mapExtended f (v.2 i)))
      rw [mapExtended_linear, he]
  | @tensor p q e g he hg =>
      change mapExtended f ((TensorProduct.AlgebraTensorModule.distribBaseChange R A
          (p.interpret C) (q.interpret C)).symm
          (e.eval ops setOps A v ⊗ₜ[A] g.eval ops setOps A v)) =
        (TensorProduct.AlgebraTensorModule.distribBaseChange R B (p.interpret C) (q.interpret C)).symm
          (e.eval ops setOps B (v.1, fun i => mapExtended f (v.2 i)) ⊗ₜ[B]
            g.eval ops setOps B (v.1, fun i => mapExtended f (v.2 i)))
      rw [mapExtended_tensor, he, hg]
  | add e g he hg =>
      change mapExtended f (e.eval ops setOps A v + g.eval ops setOps A v) =
        e.eval ops setOps B (v.1, fun i => mapExtended f (v.2 i)) +
          g.eval ops setOps B (v.1, fun i => mapExtended f (v.2 i))
      rw [map_add, he, hg]

/-- Tensor-extended quantities preserve coefficient-algebra maps. -/
private theorem extendedQuantity_map {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (q : QuantityCandidate ops Q A)
    (i : Q.Quantity) (x : ExtendedInput (C := C) A (Q.type i).generators) :
    f (extendedQuantity ops Q A q i x) =
      extendedQuantity ops Q B (f.toLinearMap.comp q) i (mapExtended f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => exact map_mul f a (q (quantityGenerator ops Q i x))
  | add x y hx hy => simp only [map_add, hx, hy]

/-- API naturality of the independent semantics for every coefficient
algebra map. The set inputs and the written syntax remain fixed. -/
theorem ScalarLawTerm.eval_map {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {V : LawInputs S J}
    (e : ScalarLawTerm τ V Q) (q : QuantityCandidate ops Q A) (v : ActualLawInput C V A) :
    f (e.eval ops setOps Q A q v) =
      e.eval ops setOps Q B (f.toLinearMap.comp q) (v.1, fun i => mapExtended f (v.2 i)) := by
  induction e with
  | scalar a => exact f.commutes (algebraMap k R a)
  | quantity i arg =>
      change f (extendedQuantity ops Q A q i _) = extendedQuantity ops Q B _ i _
      rw [extendedQuantity_map, ModuleInputTerm.eval_map]
  | add e g he hg => exact (map_add f _ _).trans (congrArg₂ (· + ·) he hg)
  | mul e g he hg => exact (map_mul f _ _).trans (congrArg₂ (· * ·) he hg)
  | neg e he => exact (map_neg f _).trans (congrArg Neg.neg he)

/-- Definition 6.9: Law satisfaction on all coefficient changes and all
local inputs. The statement is independent of generating families and ideals. -/
def QuantityLawPresentation.UniversallyHolds (L : QuantityLawPresentation C τ Q)
    (q : QuantityCandidate ops Q R) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (l : L.Law)
    (v : ActualLawInput C (L.inputs l) A), v.1 ∈ L.allowedSets l →
    (L.left l).eval ops setOps Q A ((Algebra.linearMap R A).comp q) v =
      (L.right l).eval ops setOps Q A ((Algebra.linearMap R A).comp q) v

/-- A generating family carries its actual vectors. Spanning is a separate
predicate and is never silently assumed for arbitrary vector families. -/
structure InputGenerators (C : AffineCarriers R S J) (V : LawInputs S J) where
  Index : Fin V.moduleArity → Type u
  vector (i : Fin V.moduleArity) : Index i → (V.moduleType i).interpret C

/-- The spanning property required of the independently chosen input family. -/
def InputGenerators.Spans {V : LawInputs S J} (G : InputGenerators C V) : Prop :=
  ∀ i, Submodule.span R (Set.range (G.vector i)) = ⊤

/-- Every finite support for every module slot participates in the residual
construction. No finite restriction is placed on the full generating family. -/
abbrev FormalSupport {V : LawInputs S J} (G : InputGenerators C V) :=
  ∀ i, Finset (G.Index i)

/-- The independent variables belonging to a particular tuple of finite supports. -/
abbrev FormalVariable {V : LawInputs S J} (G : InputGenerators C V) (F : FormalSupport G) :=
  Σ i, {a // a ∈ F i}

/-- Residuals are obtained by evaluating the original written terms on
the finite formal sum in every module slot and the universal quantity. -/
def formalResidual (ops : PrimitiveLinearInterpretation C σ)
    (setOps : PrimitiveSetInterpretation C τ) (Q : QuantitySignature k S J σ) (L : QuantityLawPresentation C τ Q)
    (G : ∀ l, InputGenerators C (L.inputs l)) (l : L.Law)
    (γ : {γ // γ ∈ L.allowedSets l}) (F : FormalSupport (G l)) :
    MvPolynomial (FormalVariable (G l) F) (SymmetricAlgebra R (quantityModule ops Q)) := by
  classical
  let B := SymmetricAlgebra R (quantityModule ops Q)
  let P := MvPolynomial (FormalVariable (G l) F) B
  let q : QuantityCandidate ops Q P :=
    (IsScalarTower.toAlgHom R B P).toLinearMap.comp
      (SymmetricAlgebra.ι R (quantityModule ops Q))
  let v : ActualLawInput C (L.inputs l) P :=
    (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a)
  exact (L.left l).eval ops setOps Q P q v - (L.right l).eval ops setOps Q P q v

/-- Definition 6.9: take every Law, allowed set tuple, finite support,
and monomial exponent, including zero and mixed exponents. -/
def residualIdeal (L : QuantityLawPresentation C τ Q)
    (G : ∀ l, InputGenerators C (L.inputs l)) :
    Ideal (SymmetricAlgebra R (quantityModule ops Q)) :=
  Ideal.span {a | ∃ l γ F m, a = MvPolynomial.coeff m (formalResidual ops setOps Q L G l γ F)}

/-- The semantics of a universal residual agrees with the original Law
under its actual quantity candidate and formal local input. -/
theorem formalResidual_eval (L : QuantityLawPresentation C τ Q)
    (G : ∀ l, InputGenerators C (L.inputs l)) (l : L.Law)
    (γ : {γ // γ ∈ L.allowedSets l}) (F : FormalSupport (G l))
    (A : Type u) [CommRing A] [Algebra R A] (q : QuantityCandidate ops Q A)
    (z : FormalVariable (G l) F → A) :
    MvPolynomial.eval₂ (SymmetricAlgebra.lift q).toRingHom z
      (formalResidual ops setOps Q L G l γ F) =
      (L.left l).eval ops setOps Q A q
        (γ.val, fun i => ∑ a : {a // a ∈ F i}, z ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a) -
      (L.right l).eval ops setOps Q A q
        (γ.val, fun i => ∑ a : {a // a ∈ F i}, z ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a) := by
  classical
  let B := SymmetricAlgebra R (quantityModule ops Q)
  let P := MvPolynomial (FormalVariable (G l) F) B
  let q₀ : QuantityCandidate ops Q P :=
    (IsScalarTower.toAlgHom R B P).toLinearMap.comp
      (SymmetricAlgebra.ι R (quantityModule ops Q))
  let v₀ : ActualLawInput C (L.inputs l) P :=
    (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a)
  let f : P →ₐ[R] A := {
    MvPolynomial.eval₂Hom (SymmetricAlgebra.lift q).toRingHom z with
    commutes' := by
      intro r
      change MvPolynomial.eval₂ _ _ (MvPolynomial.C (algebraMap R B r)) = _
      simp }
  have hq : f.toLinearMap.comp q₀ = q := by
    ext x
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C (SymmetricAlgebra.ι R _ x)) = q x
    simp
  have hv : (v₀.1, fun i => mapExtended f (v₀.2 i)) =
      (γ.val, fun i => ∑ a : {a // a ∈ F i}, z ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a) := by
    congr 1
    funext i
    change mapExtended f (∑ a : {a // a ∈ F i},
        MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    change MvPolynomial.eval₂ (SymmetricAlgebra.lift q).toRingHom z
        (MvPolynomial.X ⟨i, a⟩) ⊗ₜ[R] (G l).vector i a = _
    rw [MvPolynomial.eval₂_X]
  change f ((L.left l).eval ops setOps Q P q₀ v₀ -
    (L.right l).eval ops setOps Q P q₀ v₀) = _
  rw [map_sub, ScalarLawTerm.eval_map, ScalarLawTerm.eval_map, hq, hv]

/-- Spanning input families express every extended input by a finite support. -/
private theorem extendedInput_exists_support {V : LawInputs S J}
    (G : InputGenerators C V) (spans : G.Spans) (A : Type u)
    [CommRing A] [Algebra R A] (v : ∀ i, ExtendedInput (C := C) A (V.moduleType i)) :
    ∃ (F : FormalSupport G) (z : FormalVariable G F → A),
      v = fun i => ∑ a : {a // a ∈ F i}, z ⟨i, a⟩ ⊗ₜ[R] G.vector i a := by
  classical
  have hspan (i : Fin V.moduleArity) :
      Submodule.span A (Set.range (fun a => (1 : A) ⊗ₜ[R] G.vector i a)) = ⊤ := by
    have h := congrArg (fun p : Submodule R ((V.moduleType i).interpret C) => p.baseChange A)
      (spans i)
    simpa only [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] using h
  have hex (i : Fin V.moduleArity) : ∃ d : G.Index i →₀ A,
      (d.sum fun a c => c • ((1 : A) ⊗ₜ[R] G.vector i a)) = v i := by
    apply Finsupp.mem_span_range_iff_exists_finsupp.mp
    rw [hspan]
    trivial
  choose d hd using hex
  refine ⟨fun i => (d i).support, fun a => d a.1 a.2, ?_⟩
  funext i
  rw [← hd i]
  simp only [Finsupp.sum, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (Finset.sum_attach _ _).symm

/-- The symmetric-algebra lift preserves composition on quantity values. -/
private theorem symmetricLift_comp {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (q : QuantityCandidate ops Q A) :
    SymmetricAlgebra.lift (f.toLinearMap.comp q) = f.comp (SymmetricAlgebra.lift q) := by
  apply SymmetricAlgebra.algHom_ext
  ext x
  change SymmetricAlgebra.lift (f.toLinearMap.comp q) (SymmetricAlgebra.ι R _ x) =
    f (SymmetricAlgebra.lift q (SymmetricAlgebra.ι R _ x))
  rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

/-- Killing residual coefficients implies the written Law on every actual input. -/
private theorem scalarLaw_eq_of_ideal_le_ker
    (L : QuantityLawPresentation C τ Q) (G : ∀ l, InputGenerators C (L.inputs l))
    (spans : ∀ l, (G l).Spans) (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops Q A)
    (h : residualIdeal ops setOps Q L G ≤ RingHom.ker (SymmetricAlgebra.lift q).toRingHom)
    (l : L.Law) (v : ActualLawInput C (L.inputs l) A) (hv : v.1 ∈ L.allowedSets l) :
    (L.left l).eval ops setOps Q A q v = (L.right l).eval ops setOps Q A q v := by
  classical
  obtain ⟨F, z, hz⟩ := extendedInput_exists_support (G l) (spans l) A v.2
  have hzero : MvPolynomial.map (SymmetricAlgebra.lift q).toRingHom
      (formalResidual ops setOps Q L G l ⟨v.1, hv⟩ F) = 0 := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact h (Ideal.subset_span ⟨l, ⟨v.1, hv⟩, F, m, rfl⟩)
  have heval := formalResidual_eval ops setOps Q L G l ⟨v.1, hv⟩ F A q z
  rw [MvPolynomial.eval₂_eq_eval_map, hzero, map_zero] at heval
  have hv' : (v.1, fun i => ∑ a : {a // a ∈ F i}, z ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a) = v := by
    rw [← hz]
    exact Prod.eta v
  rw [hv'] at heval
  exact sub_eq_zero.mp heval.symm

/-- Universal Law satisfaction is equivalent to killing every residual
coefficient; it is not the definition of satisfaction. -/
theorem universallyHolds_iff_residualIdeal_le_ker
    (L : QuantityLawPresentation C τ Q) (G : ∀ l, InputGenerators C (L.inputs l))
    (spans : ∀ l, (G l).Spans) (q : QuantityCandidate ops Q R) :
    L.UniversallyHolds ops setOps Q q ↔
      residualIdeal ops setOps Q L G ≤ RingHom.ker (SymmetricAlgebra.lift q).toRingHom := by
  classical
  constructor
  · intro valid
    apply Ideal.span_le.mpr
    rintro a ⟨l, γ, F, m, rfl⟩
    let P := MvPolynomial (FormalVariable (G l) F) R
    let qP : QuantityCandidate ops Q P := (Algebra.linearMap R P).comp q
    let vP : ActualLawInput C (L.inputs l) P :=
      (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a)
    have hLift : (SymmetricAlgebra.lift qP).toRingHom =
        MvPolynomial.C.comp (SymmetricAlgebra.lift q).toRingHom := by
      change (SymmetricAlgebra.lift ((IsScalarTower.toAlgHom R R P).toLinearMap.comp q)).toRingHom = _
      rw [symmetricLift_comp]
      rfl
    have heval := formalResidual_eval ops setOps Q L G l γ F P qP MvPolynomial.X
    have hvalid := valid P l vP γ.property
    rw [hvalid, sub_self, hLift] at heval
    change MvPolynomial.map (SymmetricAlgebra.lift q).toRingHom
        (formalResidual ops setOps Q L G l γ F) = 0 at heval
    have hc := congrArg (MvPolynomial.coeff m) heval
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
    exact hc
  · intro h A _ _ l v hv
    apply scalarLaw_eq_of_ideal_le_ker ops setOps Q L G spans A _ _ l v hv
    intro a ha
    change SymmetricAlgebra.lift ((Algebra.linearMap R A).comp q) a = 0
    change SymmetricAlgebra.lift ((IsScalarTower.toAlgHom R R A).toLinearMap.comp q) a = 0
    rw [symmetricLift_comp, AlgHom.comp_apply]
    change algebraMap R A (SymmetricAlgebra.lift q a) = 0
    have hz : SymmetricAlgebra.lift q a = 0 := h ha
    rw [hz, map_zero]

/-- A spanning input family contains the residual ideal of every vector family. -/
private theorem residualIdeal_le_of_spanning
    (L : QuantityLawPresentation C τ Q) (G G' : ∀ l, InputGenerators C (L.inputs l))
    (spans : ∀ l, (G l).Spans) :
    residualIdeal ops setOps Q L G' ≤ residualIdeal ops setOps Q L G := by
  classical
  let I := residualIdeal ops setOps Q L G
  let A := SymmetricAlgebra R (quantityModule ops Q) ⧸ I
  let π := Ideal.Quotient.mkₐ R I
  apply Ideal.span_le.mpr
  rintro a ⟨l, γ, F, m, rfl⟩
  let P := MvPolynomial (FormalVariable (G' l) F) A
  let f : SymmetricAlgebra R (quantityModule ops Q) →ₐ[R] P :=
    (IsScalarTower.toAlgHom R A P).comp π
  let qP : QuantityCandidate ops Q P := f.toLinearMap.comp
    (SymmetricAlgebra.ι R (quantityModule ops Q))
  have hLift : SymmetricAlgebra.lift qP = f := by
    rw [symmetricLift_comp, SymmetricAlgebra.lift_ι, AlgHom.comp_id]
  have hker : I ≤ RingHom.ker (SymmetricAlgebra.lift qP).toRingHom := by
    intro b hb
    change SymmetricAlgebra.lift qP b = 0
    rw [hLift]
    change MvPolynomial.C (Ideal.Quotient.mk I b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  let vP : ActualLawInput C (L.inputs l) P :=
    (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G' l).vector i a)
  have hvalid := scalarLaw_eq_of_ideal_le_ker ops setOps Q L G spans P qP hker l vP γ.property
  have heval := formalResidual_eval ops setOps Q L G' l γ F P qP MvPolynomial.X
  rw [hvalid, sub_self, hLift] at heval
  change MvPolynomial.map π.toRingHom (formalResidual ops setOps Q L G' l γ F) = 0 at heval
  have hc := congrArg (MvPolynomial.coeff m) heval
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
  exact Ideal.Quotient.eq_zero_iff_mem.mp hc

/-- Changing any of the generating families preserves the actual ideal. -/
theorem residualIdeal_generators_independent (L : QuantityLawPresentation C τ Q)
    (G G' : ∀ l, InputGenerators C (L.inputs l))
    (spans : ∀ l, (G l).Spans) (spans' : ∀ l, (G' l).Spans) :
    residualIdeal ops setOps Q L G = residualIdeal ops setOps Q L G' := by
  exact le_antisymm (residualIdeal_le_of_spanning ops setOps Q L G' G spans')
    (residualIdeal_le_of_spanning ops setOps Q L G G' spans)

/-- Base change retains the fixed written Law syntax and its original set
indices. Module inputs change by the tensor rule, not by free re-enumeration. -/
def QuantityLawPresentation.baseChange (L : QuantityLawPresentation C τ Q)
    (A : Type u) [CommRing A] [Algebra R A] :
    QuantityLawPresentation (C.baseChange A) τ Q where
  Law := L.Law
  inputs := L.inputs
  allowedSets := L.allowedSets
  left := L.left
  right := L.right

/-- Primitive set maps on a splitting chart retain their original indices. -/
def PrimitiveSetInterpretation.baseChange (setOps : PrimitiveSetInterpretation C τ)
    (A : Type u) [CommRing A] [Algebra R A] : PrimitiveSetInterpretation (C.baseChange A) τ where
  map := setOps.map

/-- Tensor the chosen input generators with fixed index sets. -/
def InputGenerators.baseChange {V : LawInputs S J} (G : InputGenerators C V)
    (A : Type u) [CommRing A] [Algebra R A] : InputGenerators (C.baseChange A) V := by
  exact {
    Index := G.Index
    vector := fun i a => ((V.moduleType i).baseChangeIso C A).hom (1 ⊗ₜ[R] G.vector i a) }

/-- Iterated scalar extension of an input is compared with interpretation
on the base-changed carriers. This API uses the original tensor comparison. -/
private def inputBaseChangeComparison (C : AffineCarriers R S J)
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (p : LinearInputType S J) :
    (B ⊗[R] p.interpret C) ≃ₗ[B] (B ⊗[A] p.interpret (C.baseChange A)) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B (p.interpret C)).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (p.baseChangeIso C A).toLinearEquiv)

/-- Iterated extension sends a pure tensor to its original base-changed input. -/
private theorem inputBaseChangeComparison_tmul
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (p : LinearInputType S J)
    (b : B) (x : p.interpret C) :
    inputBaseChangeComparison C A B p (b ⊗ₜ[R] x) =
      b ⊗ₜ[A] (p.baseChangeIso C A).hom (1 ⊗ₜ[R] x) := rfl

/-- The iterated-extension comparison preserves written linear expressions. -/
private theorem inputBaseChangeComparison_linear
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Algebra k A] [IsScalarTower k R A]
    {p q : LinearInputType S J} (e : LinearExpression (k := k) S J σ p q)
    (x : B ⊗[R] p.interpret C) :
    inputBaseChangeComparison C A B q ((e.eval ops).baseChange B x) =
      (e.eval (ops.baseChange A)).baseChange B (inputBaseChangeComparison C A B p x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x =>
      change b ⊗ₜ[A] (q.baseChangeIso C A).hom (1 ⊗ₜ[R] e.eval ops x) =
        b ⊗ₜ[A] e.eval (ops.baseChange A) ((p.baseChangeIso C A).hom (1 ⊗ₜ[R] x))
      exact congrArg (fun y => b ⊗ₜ[A] y) (e.baseChangeIso_hom_tmul_one ops A x)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The iterated-extension comparison preserves tensor input terms. -/
private theorem inputBaseChangeComparison_tensor
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (p q : LinearInputType S J)
    (x : B ⊗[R] p.interpret C) (y : B ⊗[R] q.interpret C) :
    inputBaseChangeComparison C A B (.tensor p q)
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R B
        (p.interpret C) (q.interpret C)).symm (x ⊗ₜ[B] y)) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B
        (p.interpret (C.baseChange A)) (q.interpret (C.baseChange A))).symm
          (inputBaseChangeComparison C A B p x ⊗ₜ[B] inputBaseChangeComparison C A B q y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul b x =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | tmul c y => rfl
      | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

/-- The scalar input comparison is the original coefficient-algebra map. -/
private theorem scalar_baseChange_unit (A : Type u) [CommRing A] [Algebra R A] (r : R) :
    (LinearInputType.scalar.baseChangeIso C A).hom (1 ⊗ₜ[R] r) = algebraMap R A r := by
  change r • (1 : A) = algebraMap R A r
  rw [Algebra.smul_def, mul_one]

/-- The free-set input comparison retains the original set generator. -/
private theorem freeSet_baseChange_unit (A : Type u) [CommRing A] [Algebra R A]
    (j : J) (x : C.setCarrier j) :
    (LinearInputType.freeSet j |>.baseChangeIso C A).hom (1 ⊗ₜ[R] Finsupp.single x 1) =
      Finsupp.single x (1 : A) := by
  change TensorProduct.finsuppScalarRight R A A (C.setCarrier j)
    (1 ⊗ₜ[R] Finsupp.single x 1) = _
  rw [TensorProduct.finsuppScalarRight_apply_tmul]
  simp

/-- Module-term semantics preserves the actual carrier base-change comparison. -/
private theorem ModuleInputTerm.eval_baseChange
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Algebra k A] [IsScalarTower k R A]
    {V : LawInputs S J} {p : LinearInputType S J}
    (e : ModuleInputTerm (k := k) (σ := σ) τ V p) (v : ActualLawInput C V B) :
    inputBaseChangeComparison C A B p (e.eval ops setOps B v) =
      e.eval (ops.baseChange A) (setOps.baseChange A) B
        (v.1, fun i => inputBaseChangeComparison C A B (V.moduleType i) (v.2 i)) := by
  induction e with
  | «variable» i => rfl
  | scalar a =>
      change inputBaseChangeComparison C A B .scalar (1 ⊗ₜ[R] algebraMap k R a) =
        1 ⊗ₜ[A] algebraMap k A a
      rw [inputBaseChangeComparison_tmul, scalar_baseChange_unit,
        ← IsScalarTower.algebraMap_apply k R A]
  | setGenerator t =>
      change inputBaseChangeComparison C A B (.freeSet _)
        (1 ⊗ₜ[R] Finsupp.single (t.eval setOps v.1) 1) = _
      rw [inputBaseChangeComparison_tmul, freeSet_baseChange_unit]
      rfl
  | linear g e he =>
      change inputBaseChangeComparison C A B _ ((g.eval ops).baseChange B (e.eval ops setOps B v)) =
        (g.eval (ops.baseChange A)).baseChange B
          (e.eval (ops.baseChange A) (setOps.baseChange A) B
            (v.1, fun i => inputBaseChangeComparison C A B (V.moduleType i) (v.2 i)))
      rw [inputBaseChangeComparison_linear, he]
  | @tensor p q e g he hg =>
      change inputBaseChangeComparison C A B (.tensor p q)
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R B (p.interpret C) (q.interpret C)).symm
            (e.eval ops setOps B v ⊗ₜ[B] g.eval ops setOps B v)) =
        (TensorProduct.AlgebraTensorModule.distribBaseChange A B
          (p.interpret (C.baseChange A)) (q.interpret (C.baseChange A))).symm
            (e.eval (ops.baseChange A) (setOps.baseChange A) B
              (v.1, fun i => inputBaseChangeComparison C A B (V.moduleType i) (v.2 i)) ⊗ₜ[B]
            g.eval (ops.baseChange A) (setOps.baseChange A) B
              (v.1, fun i => inputBaseChangeComparison C A B (V.moduleType i) (v.2 i)))
      rw [inputBaseChangeComparison_tensor, he, hg]
  | add e g he hg =>
      change inputBaseChangeComparison C A B _ (e.eval ops setOps B v + g.eval ops setOps B v) =
        e.eval (ops.baseChange A) (setOps.baseChange A) B
          (v.1, fun i => inputBaseChangeComparison C A B (V.moduleType i) (v.2 i)) +
        g.eval (ops.baseChange A) (setOps.baseChange A) B
          (v.1, fun i => inputBaseChangeComparison C A B (V.moduleType i) (v.2 i))
      rw [map_add, he, hg]

/-- Quantities agreeing on original generators agree on all extended inputs. -/
private theorem extendedQuantity_baseChange
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Algebra k A] [IsScalarTower k R A]
    (qR : QuantityCandidate ops Q B) (qA : QuantityCandidate (ops.baseChange A) Q B)
    (hq : ∀ i (x : (Q.type i).generators.interpret C),
      qR (quantityGenerator ops Q i x) = qA (quantityGenerator (ops.baseChange A) Q i
        (((Q.type i).generators.baseChangeIso C A).hom (1 ⊗ₜ[R] x))))
    (i : Q.Quantity) (x : ExtendedInput (C := C) B (Q.type i).generators) :
    extendedQuantity ops Q B qR i x =
      extendedQuantity (ops.baseChange A) Q B qA i
        (inputBaseChangeComparison C A B (Q.type i).generators x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x => exact congrArg (b * ·) (hq i x)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The original scalar AST commutes with base change of its carriers. -/
private theorem ScalarLawTerm.eval_baseChange
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Algebra k A] [IsScalarTower k R A]
    (qR : QuantityCandidate ops Q B) (qA : QuantityCandidate (ops.baseChange A) Q B)
    (hq : ∀ i (x : (Q.type i).generators.interpret C),
      qR (quantityGenerator ops Q i x) = qA (quantityGenerator (ops.baseChange A) Q i
        (((Q.type i).generators.baseChangeIso C A).hom (1 ⊗ₜ[R] x))))
    {V : LawInputs S J} (e : ScalarLawTerm τ V Q) (v : ActualLawInput C V B) :
    e.eval ops setOps Q B qR v =
      e.eval (ops.baseChange A) (setOps.baseChange A) Q B qA
        (v.1, fun i => inputBaseChangeComparison C A B (V.moduleType i) (v.2 i)) := by
  induction e with
  | scalar a =>
      change algebraMap R B (algebraMap k R a) = algebraMap A B (algebraMap k A a)
      rw [IsScalarTower.algebraMap_apply R A B, ← IsScalarTower.algebraMap_apply k R A]
  | quantity i arg =>
      change extendedQuantity ops Q B qR i (arg.eval ops setOps B v) =
        extendedQuantity (ops.baseChange A) Q B qA i _
      rw [extendedQuantity_baseChange ops Q A B qR qA hq, ModuleInputTerm.eval_baseChange]
  | add e g he hg => exact congrArg₂ (· + ·) he hg
  | mul e g he hg => exact congrArg₂ (· * ·) he hg
  | neg e he => exact congrArg Neg.neg he

/-- The coordinate-algebra map induced by tensor base change of the
original quantity module. -/
def quantityBaseChangeMap (A : Type u) [CommRing A] [Algebra R A]
    [Algebra k A] [IsScalarTower k R A] :
    SymmetricAlgebra R (quantityModule ops Q) →+*
      SymmetricAlgebra A (quantityModule (ops.baseChange A) Q) := by
  classical
  let N := quantityModule (ops.baseChange A) Q
  let T := SymmetricAlgebra A N
  letI : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : quantityModule ops Q →ₗ[R] T := DFinsupp.lsum R (fun i =>
    (((SymmetricAlgebra.ι A N).comp
      ((DFinsupp.lsingle i).comp ((Q.type i).baseChangeIso C ops A).hom.hom)).restrictScalars R).comp
        (TensorProduct.mk R A ((Q.type i).module C ops) 1))
  exact (SymmetricAlgebra.lift f).toRingHom

/-- The quantity coordinate map preserves the original coefficient ring. -/
private theorem quantityBaseChangeMap_algebraMap
    (A : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A] (r : R) :
    quantityBaseChangeMap ops Q A (algebraMap R (SymmetricAlgebra R (quantityModule ops Q)) r) =
      algebraMap A (SymmetricAlgebra A (quantityModule (ops.baseChange A) Q)) (algebraMap R A r) := by
  classical
  let N := quantityModule (ops.baseChange A) Q
  let T := SymmetricAlgebra A N
  letI : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change (SymmetricAlgebra.lift _) (algebraMap R (SymmetricAlgebra R (quantityModule ops Q)) r) =
    algebraMap R T r
  exact (SymmetricAlgebra.lift _).commutes r

/-- The coordinate map sends each original quantity input to its tensor extension. -/
private theorem quantityBaseChangeMap_ι_generator
    (A : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    (i : Q.Quantity) (x : (Q.type i).generators.interpret C) :
    quantityBaseChangeMap ops Q A
        (SymmetricAlgebra.ι R (quantityModule ops Q) (quantityGenerator ops Q i x)) =
      SymmetricAlgebra.ι A (quantityModule (ops.baseChange A) Q)
        (quantityGenerator (ops.baseChange A) Q i
          (((Q.type i).generators.baseChangeIso C A).hom (1 ⊗ₜ[R] x))) := by
  classical
  let N := quantityModule (ops.baseChange A) Q
  let T := SymmetricAlgebra A N
  letI : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change (SymmetricAlgebra.lift _) (SymmetricAlgebra.ι R (quantityModule ops Q)
    (quantityGenerator ops Q i x)) = _
  rw [SymmetricAlgebra.lift_ι_apply]
  change (DFinsupp.lsum R _) (DFinsupp.single (β := fun i => (Q.type i).module C ops) i
    (((Q.type i).differential.eval ops).range.mkQ x)) = _
  rw [DFinsupp.lsum_single]
  exact congrArg (fun y => SymmetricAlgebra.ι A (quantityModule (ops.baseChange A) Q)
    (DFinsupp.single i y)) ((Q.type i).baseChangeIso_hom_tmul_mkQ C ops A x)

/-- Every finite-support residual commutes with the quantity coordinate map. -/
private theorem formalResidual_baseChange
    (L : QuantityLawPresentation C τ Q) (G : ∀ l, InputGenerators C (L.inputs l))
    (A : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    (l : L.Law) (γ : {γ // γ ∈ L.allowedSets l}) (F : FormalSupport (G l)) :
    MvPolynomial.map (quantityBaseChangeMap ops Q A) (formalResidual ops setOps Q L G l γ F) =
      formalResidual (ops.baseChange A) (setOps.baseChange A) Q (L.baseChange Q A)
        (fun l => (G l).baseChange A) l γ F := by
  classical
  let N := quantityModule (ops.baseChange A) Q
  let T := SymmetricAlgebra A N
  letI : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P := MvPolynomial (FormalVariable (G l) F) T
  let f : SymmetricAlgebra R (quantityModule ops Q) →ₐ[R] P := {
    MvPolynomial.C.comp (quantityBaseChangeMap ops Q A) with
    commutes' := by
      intro r
      change MvPolynomial.C (quantityBaseChangeMap ops Q A
        (algebraMap R (SymmetricAlgebra R (quantityModule ops Q)) r)) = algebraMap R P r
      rw [quantityBaseChangeMap_algebraMap]
      rfl }
  let qR : QuantityCandidate ops Q P := f.toLinearMap.comp
    (SymmetricAlgebra.ι R (quantityModule ops Q))
  let qA : QuantityCandidate (ops.baseChange A) Q P :=
    (IsScalarTower.toAlgHom A T P).toLinearMap.comp (SymmetricAlgebra.ι A N)
  have hq (i : Q.Quantity) (x : (Q.type i).generators.interpret C) :
      qR (quantityGenerator ops Q i x) = qA (quantityGenerator (ops.baseChange A) Q i
        (((Q.type i).generators.baseChangeIso C A).hom (1 ⊗ₜ[R] x))) := by
    change MvPolynomial.C (quantityBaseChangeMap ops Q A
      (SymmetricAlgebra.ι R (quantityModule ops Q) (quantityGenerator ops Q i x))) = _
    rw [quantityBaseChangeMap_ι_generator]
    rfl
  let vR : ActualLawInput C (L.inputs l) P :=
    (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a)
  have hv : (vR.1, fun i => inputBaseChangeComparison C A P ((L.inputs l).moduleType i) (vR.2 i)) =
      (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[A]
        ((G l).baseChange A).vector i a.val) := by
    congr 1
    funext i
    change inputBaseChangeComparison C A P _ (∑ a : {a // a ∈ F i},
      MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rfl
  have hLift : SymmetricAlgebra.lift qR = f := by
    rw [symmetricLift_comp, SymmetricAlgebra.lift_ι, AlgHom.comp_id]
  have heval := formalResidual_eval ops setOps Q L G l γ F P qR MvPolynomial.X
  rw [hLift] at heval
  change MvPolynomial.map (quantityBaseChangeMap ops Q A) (formalResidual ops setOps Q L G l γ F) =
    (L.left l).eval ops setOps Q P qR vR - (L.right l).eval ops setOps Q P qR vR at heval
  rw [ScalarLawTerm.eval_baseChange ops setOps Q A P qR qA hq,
    ScalarLawTerm.eval_baseChange ops setOps Q A P qR qA hq, hv] at heval
  exact heval

/-- All-coefficient residuals commute with every ring map. This equality
uses the image ideal. The spanning hypothesis is retained in this API to
match generator-independent residual ideals; the coefficient calculation
`formalResidual_baseChange` itself holds for arbitrary vector families. -/
theorem residualIdeal_baseChange (L : QuantityLawPresentation C τ Q)
    (G : ∀ l, InputGenerators C (L.inputs l)) (spans : ∀ l, (G l).Spans)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A] :
    (residualIdeal ops setOps Q L G).map (quantityBaseChangeMap ops Q A) =
      residualIdeal (ops.baseChange A) (setOps.baseChange A) Q (L.baseChange Q A)
        (fun l => (G l).baseChange A) := by
  classical
  unfold residualIdeal
  rw [Ideal.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨b, ⟨l, γ, F, m, rfl⟩, rfl⟩
    exact ⟨l, γ, F, m, by rw [← MvPolynomial.coeff_map, formalResidual_baseChange]⟩
  · rintro ⟨l, γ, F, m, rfl⟩
    refine ⟨_, ⟨l, γ, F, m, rfl⟩, ?_⟩
    rw [← MvPolynomial.coeff_map, formalResidual_baseChange]

/-- Orthogonality eliminates every cross term in a product of patched scalars. -/
private theorem patched_mul {A : Type u} [CommRing A]
    {ι : Type u} [Fintype ι] (e : ι → A) (he : CompleteOrthogonalIdempotents e)
    (a b : ι → A) :
    (∑ i, e i * a i) * (∑ i, e i * b i) = ∑ i, e i * (a i * b i) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum, mul_mul_mul_comm]
  simp only [he.mul_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Finite orthogonal-idempotent partitions remove every mixed piece
in a scalar polynomial expression, including repeated quantity occurrences. -/
theorem clopen_polynomial_residual {A : Type u} [CommRing A]
    {ι : Type u} [Fintype ι] (e : ι → A) (he : CompleteOrthogonalIdempotents e)
    {V : Type u} (p : MvPolynomial V A) (v : ι → V → A) :
    MvPolynomial.eval (fun x => ∑ i, e i * v i x) p =
      ∑ i, e i * MvPolynomial.eval (v i) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.eval_C, ← Finset.sum_mul, he.complete, one_mul]
  | add p q hp hq =>
      simp only [MvPolynomial.eval_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p x hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, hp]
      exact patched_mul e he _ _

/-- The canonical family is only one possible generating family for the
input module; the residual independence theorem permits every other one. -/
def canonicalInputGenerators (V : LawInputs S J) : InputGenerators C V where
  Index i := (V.moduleType i).interpret C
  vector _ := id

/-- The full underlying family spans, without assuming freeness. -/
theorem canonicalInputGenerators_spans (V : LawInputs S J) :
    (canonicalInputGenerators (C := C) V).Spans := by
  intro i
  change Submodule.span R (Set.range (id : (V.moduleType i).interpret C → (V.moduleType i).interpret C)) = ⊤
  rw [Set.range_id, Submodule.span_univ]

/-- The original quantity/Law quotient algebra on an affine splitting chart. -/
abbrev quantityLawAlgebra (L : QuantityLawPresentation C τ Q)
    (G : ∀ l, InputGenerators C (L.inputs l)) :=
  SymmetricAlgebra R (quantityModule ops Q) ⧸ residualIdeal ops setOps Q L G

/-- Theorem 6.10 on an affine chart: the actual original quantity models,
with independent universal semantics, are the points of the Sym quotient. -/
def quantityModelsAlgHomEquiv (L : QuantityLawPresentation C τ Q)
    (G : ∀ l, InputGenerators C (L.inputs l)) (spans : ∀ l, (G l).Spans) :
    {q : QuantityCandidate ops Q R // L.UniversallyHolds ops setOps Q q} ≃
      (quantityLawAlgebra ops setOps Q L G →ₐ[R] R) := by
  let I := residualIdeal ops setOps Q L G
  let π := Ideal.Quotient.mkₐ R I
  let forward (q : {q : QuantityCandidate ops Q R // L.UniversallyHolds ops setOps Q q}) :
      quantityLawAlgebra ops setOps Q L G →ₐ[R] R :=
    Ideal.Quotient.liftₐ I (SymmetricAlgebra.lift q.val)
      (fun a ha => (universallyHolds_iff_residualIdeal_le_ker ops setOps Q L G spans q.val).mp
        q.property ha)
  let back (f : quantityLawAlgebra ops setOps Q L G →ₐ[R] R) : QuantityCandidate ops Q R :=
    f.toLinearMap.comp (π.toLinearMap.comp (SymmetricAlgebra.ι R (quantityModule ops Q)))
  have back_lift (f : quantityLawAlgebra ops setOps Q L G →ₐ[R] R) :
      SymmetricAlgebra.lift (back f) = f.comp π := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    simp [back]
    rfl
  let inverse (f : quantityLawAlgebra ops setOps Q L G →ₐ[R] R) :
      {q : QuantityCandidate ops Q R // L.UniversallyHolds ops setOps Q q} :=
    ⟨back f, (universallyHolds_iff_residualIdeal_le_ker ops setOps Q L G spans (back f)).mpr (by
      intro a ha
      change SymmetricAlgebra.lift (back f) a = 0
      rw [back_lift, AlgHom.comp_apply]
      change f (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])⟩
  refine { toFun := forward, invFun := inverse, left_inv := ?_, right_inv := ?_ }
  · intro q
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change forward q (π (SymmetricAlgebra.ι R _ x)) = q.val x
    have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I (SymmetricAlgebra.lift q.val)
      (fun a ha => (universallyHolds_iff_residualIdeal_le_ker ops setOps Q L G spans q.val).mp
        q.property ha)) (SymmetricAlgebra.ι R _ x)
    simpa only [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply] using h
  · intro f
    apply Ideal.Quotient.algHom_ext
    change (Ideal.Quotient.liftₐ I (SymmetricAlgebra.lift (back f)) _).comp π = f.comp π
    rw [Ideal.Quotient.liftₐ_comp, back_lift]

/-- Primitive syntax for a single linear quantity with no additional
operations; this supplies the two residual calculations of Section 6.5. -/
def linearExampleSignature : PrimitiveLinearSignature PUnit.{u+1} PEmpty.{u+1} where
  Symbol := PEmpty.{u+1}
  source := PEmpty.elim
  target := PEmpty.elim

/-- The set side is unused in the linear examples. -/
def linearExampleSetSignature : PrimitiveSetSignature PEmpty.{u+1} where
  Symbol := PEmpty.{u+1}
  arity := PEmpty.elim
  input o := PEmpty.elim o
  output := PEmpty.elim

/-- A linear quantity on the specified rank, with an empty relation module. -/
def linearExampleQuantities : QuantitySignature R PUnit.{u+1} PEmpty.{u+1} linearExampleSignature where
  Quantity := PUnit.{u+1}
  type _ := {
    relations := .sum PEmpty.{u+1} PEmpty.elim
    generators := .module PUnit.unit
    differential := .zero _ _ }

/-- The affine carrier in the actual rank-one/rank-two examples. -/
def linearExampleCarriers (d : ℕ) : AffineCarriers R PUnit.{u+1} PEmpty.{u+1} where
  moduleCarrier _ := ModuleCat.of R (Fin d → R)
  setCarrier := PEmpty.elim

/-- There are no primitive operation symbols in these linear examples. -/
def linearExampleOperations (d : ℕ) :
    PrimitiveLinearInterpretation (linearExampleCarriers (R := R) d) linearExampleSignature where
  map o := PEmpty.elim o

/-- There are no set operation symbols in these linear examples. -/
def linearExampleSetOperations (d : ℕ) :
    PrimitiveSetInterpretation (linearExampleCarriers (R := R) d) linearExampleSetSignature where
  map o := PEmpty.elim o

/-- One entire module input, with no set variables. -/
def linearExampleInputs : LawInputs PUnit.{u+1} PEmpty.{u+1} where
  moduleArity := 1
  moduleType _ := .module PUnit.unit
  setArity := 0
  setType := Fin.elim0

/-- The written quantity application to the repeated module input. -/
def linearExampleApplication : ScalarLawTerm linearExampleSetSignature linearExampleInputs
    (linearExampleQuantities (R := R)) := .quantity PUnit.unit (.variable ⟨0, by decide⟩)

/-- The original square-zero Law, with its full module input. -/
def linearSquareZeroLaws (d : ℕ) : QuantityLawPresentation (linearExampleCarriers (R := R) d)
    linearExampleSetSignature (linearExampleQuantities (R := R)) where
  Law := PUnit.{u+1}
  inputs _ := linearExampleInputs
  allowedSets _ := Set.univ
  left _ := .mul linearExampleApplication linearExampleApplication
  right _ := .scalar 0

/-- The original idempotence Law, with its full module input. -/
def linearIdempotentLaws (d : ℕ) : QuantityLawPresentation (linearExampleCarriers (R := R) d)
    linearExampleSetSignature (linearExampleQuantities (R := R)) where
  Law := PUnit.{u+1}
  inputs _ := linearExampleInputs
  allowedSets _ := Set.univ
  left _ := .mul linearExampleApplication linearExampleApplication
  right _ := linearExampleApplication

/-- Symmetric-algebra coordinates of the original linear quantity module. -/
def linearExampleCoordinates (d : ℕ) :
    SymmetricAlgebra R (quantityModule (linearExampleOperations (R := R) d)
      (linearExampleQuantities (R := R))) ≃ₐ[R] MvPolynomial (Fin d) R := by
  classical
  let K := ((linearExampleQuantities (R := R)).type PUnit.unit).module
    (linearExampleCarriers (R := R) d) (linearExampleOperations d)
  let e₁ : quantityModule (linearExampleOperations (R := R) d)
      (linearExampleQuantities (R := R)) ≃ₗ[R] K :=
    (DFinsupp.linearEquivFunOnFintype (R := R) (ι := PUnit.{u+1}) (M := fun _ => K)).trans
      (LinearEquiv.funUnique PUnit R K)
  let e₂ : K ≃ₗ[R] (Fin d → R) :=
    Submodule.quotEquivOfEqBot _ (by
      simp [linearExampleQuantities, LinearExpression.eval])
  exact SymmetricAlgebra.equivMvPolynomial ((Pi.basisFun R (Fin d)).map (e₁.trans e₂).symm)

/-- A quantity applied to an original basis vector is its named coordinate. -/
private theorem linearExampleCoordinates_ι_basis (d : ℕ) (i : Fin d) :
    linearExampleCoordinates d
      (SymmetricAlgebra.ι R _
        (quantityGenerator (linearExampleOperations (R := R) d)
          linearExampleQuantities PUnit.unit (Pi.single i 1))) = MvPolynomial.X i := by
  classical
  let K := ((linearExampleQuantities (R := R)).type PUnit.unit).module
    (linearExampleCarriers (R := R) d) (linearExampleOperations d)
  let e₁ : quantityModule (linearExampleOperations (R := R) d)
      (linearExampleQuantities (R := R)) ≃ₗ[R] K :=
    (DFinsupp.linearEquivFunOnFintype (R := R) (ι := PUnit.{u+1}) (M := fun _ => K)).trans
      (LinearEquiv.funUnique PUnit R K)
  let e₂ : K ≃ₗ[R] (Fin d → R) :=
    Submodule.quotEquivOfEqBot _ (by simp [linearExampleQuantities, LinearExpression.eval])
  let b := (Pi.basisFun R (Fin d)).map (e₁.trans e₂).symm
  change SymmetricAlgebra.equivMvPolynomial b _ = _
  rw [← SymmetricAlgebra.equivMvPolynomial_ι_apply b i]
  apply congrArg (SymmetricAlgebra.equivMvPolynomial b)
  apply congrArg (SymmetricAlgebra.ι R _)
  apply (e₁.trans e₂).injective
  simp only [b, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  have he₁ (z : quantityModule (linearExampleOperations (R := R) d)
      (linearExampleQuantities (R := R))) :
      e₁ z = (show (Π₀ _ : PUnit.{u+1}, K) from z) PUnit.unit := rfl
  rw [LinearEquiv.trans_apply, he₁]
  exact (congrArg e₂ (quantityGenerator_apply_same (linearExampleOperations (R := R) d)
    (linearExampleQuantities (R := R)) PUnit.unit (Pi.single i 1))).trans
      (Submodule.quotEquivOfEqBot_apply_mk _ _ _)

/-- The actual free-basis input family, retaining its finite rank indices. -/
private def basisInputs (d : ℕ) :
    InputGenerators (linearExampleCarriers (R := R) d) linearExampleInputs where
  Index _ := ULift.{u} (Fin d)
  vector _ i := (Pi.single i.down 1 : Fin d → R)

/-- The independently interpreted free-basis family spans each module input. -/
private theorem basisInputs_spans (d : ℕ) :
    (basisInputs (R := R) d).Spans := by
  classical
  intro i
  change Submodule.span R (Set.range (fun i : ULift.{u} (Fin d) => (Pi.single i.down 1 : Fin d → R))) = ⊤
  have hb (j : Fin d) : (Pi.single j 1 : Fin d → R) = (Pi.basisFun R (Fin d)) j :=
    (Pi.basisFun_apply R (Fin d) j).symm
  simp_rw [hb]
  rw [show Set.range (fun i : ULift.{u} (Fin d) => (Pi.basisFun R (Fin d)) i.down) =
    Set.range (Pi.basisFun R (Fin d)) by
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j.down, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨ULift.up j, rfl⟩]
  exact (Pi.basisFun R (Fin d)).span_eq

/-- The original square-zero AST has its full polynomial residual in basis coordinates. -/
private theorem residual_square (d : ℕ)
    (γ : {γ // γ ∈ (linearSquareZeroLaws (R := R) d).allowedSets PUnit.unit})
    (F : FormalSupport (basisInputs (R := R) d)) :
    MvPolynomial.map (linearExampleCoordinates d).toRingHom
      (formalResidual (linearExampleOperations d) (linearExampleSetOperations d)
        linearExampleQuantities (linearSquareZeroLaws d) (fun _ => basisInputs d)
        PUnit.unit γ F) =
      (∑ a ∈ (F ⟨0, by decide⟩).attach,
        MvPolynomial.X (⟨(⟨0, by decide⟩ : Fin linearExampleInputs.moduleArity), a⟩ : FormalVariable (basisInputs (R := R) d) F) * MvPolynomial.C (MvPolynomial.X a.val.down)) ^ 2 := by
  classical
  simp [formalResidual, linearSquareZeroLaws, linearExampleApplication,
    ScalarLawTerm.eval, ModuleInputTerm.eval, extendedQuantity,
    map_sum, basisInputs, linearExampleCoordinates_ι_basis, pow_two]

/-- Every mixed coefficient of a squared linear form retains both ordered cross terms. -/
private theorem squared_linear_mixed_coefficient {V B : Type u} [CommRing B]
    (a b : V) (hab : a ≠ b) (t₀ t₁ : B) :
    MvPolynomial.coeff (Finsupp.single a 1 + Finsupp.single b 1)
      ((MvPolynomial.X a * MvPolynomial.C t₀ + MvPolynomial.X b * MvPolynomial.C t₁) ^ 2) =
        2 * t₀ * t₁ := by
  classical
  let m₀ : V →₀ ℕ := Finsupp.single a 1
  let m₁ : V →₀ ℕ := Finsupp.single b 1
  have h₀ : m₀ + m₀ ≠ m₀ + m₁ := by
    intro h
    have h' := congrArg (fun m : V →₀ ℕ => m a) h
    simp [m₀, m₁, hab, Finsupp.add_apply] at h'
  have h₁ : m₁ + m₁ ≠ m₀ + m₁ := by
    intro h
    have h' := congrArg (fun m : V →₀ ℕ => m b) h
    simp [m₀, m₁, Ne.symm hab, Finsupp.add_apply] at h'
  change MvPolynomial.coeff (m₀ + m₁) _ = _
  simp only [mul_comm (MvPolynomial.X a), mul_comm (MvPolynomial.X b),
    MvPolynomial.C_mul_X_eq_monomial]
  rw [show (MvPolynomial.monomial m₀ t₀ + MvPolynomial.monomial m₁ t₁) ^ 2 =
      MvPolynomial.monomial m₀ t₀ * MvPolynomial.monomial m₀ t₀ +
      MvPolynomial.monomial m₀ t₀ * MvPolynomial.monomial m₁ t₁ +
      MvPolynomial.monomial m₁ t₁ * MvPolynomial.monomial m₀ t₀ +
      MvPolynomial.monomial m₁ t₁ * MvPolynomial.monomial m₁ t₁ by ring]
  simp only [MvPolynomial.monomial_mul, MvPolynomial.coeff_add,
    MvPolynomial.coeff_monomial, h₀, h₁, add_comm m₁ m₀, if_false, if_true, zero_add, add_zero]
  ring

/-- Section 6.5 rank-two calculation for the actual written Law: the
mixed coefficient is part of the full residual ideal. -/
theorem linearSquareZero_mixed_mem :
    2 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ∈
      (residualIdeal (linearExampleOperations (R := R) 2) (linearExampleSetOperations 2)
        (linearExampleQuantities (R := R)) (linearSquareZeroLaws 2)
        (fun _ => canonicalInputGenerators linearExampleInputs)).map
          (linearExampleCoordinates 2).toRingHom := by
  classical
  let L := linearSquareZeroLaws (R := R) 2
  let G : ∀ l : L.Law, InputGenerators (linearExampleCarriers (R := R) 2) (L.inputs l) :=
    fun _ => basisInputs 2
  have hG : ∀ l, (G l).Spans := fun _ => basisInputs_spans 2
  have hcan : ∀ l : L.Law, (canonicalInputGenerators (C := linearExampleCarriers (R := R) 2)
      (L.inputs l)).Spans := fun _ => canonicalInputGenerators_spans _
  rw [residualIdeal_generators_independent (linearExampleOperations 2) (linearExampleSetOperations 2)
    linearExampleQuantities L (fun _ => canonicalInputGenerators linearExampleInputs) G hcan hG]
  let F : FormalSupport (basisInputs (R := R) 2) :=
    fun _ => (Finset.univ : Finset (ULift.{u} (Fin 2)))
  let i₀ : Fin linearExampleInputs.{u}.moduleArity := ⟨0, by decide⟩
  let e : {a : ULift.{u} (Fin 2) // a ∈ F i₀} ≃ Fin 2 := {
    toFun := fun a => a.val.down
    invFun := fun i => ⟨ULift.up i, by exact Finset.mem_univ _⟩
    left_inv := by intro a; apply Subtype.ext; exact ULift.up_down a.val
    right_inv := fun _ => rfl }
  let a₀ : FormalVariable (basisInputs (R := R) 2) F := ⟨i₀, e.symm 0⟩
  let a₁ : FormalVariable (basisInputs (R := R) 2) F := ⟨i₀, e.symm 1⟩
  have hne : a₀ ≠ a₁ := by
    intro h
    have h' := congrArg (fun a : FormalVariable (basisInputs (R := R) 2) F => a.2.val.down) h
    exact Fin.zero_ne_one h'
  let γ : {γ // γ ∈ L.allowedSets PUnit.unit} := ⟨fun i => Fin.elim0 i, Set.mem_univ _⟩
  let m := Finsupp.single a₀ 1 + Finsupp.single a₁ 1
  have hsum : (∑ a ∈ (F i₀).attach,
      MvPolynomial.X (⟨i₀, a⟩ : FormalVariable (basisInputs (R := R) 2) F) *
        MvPolynomial.C (MvPolynomial.X a.val.down : MvPolynomial (Fin 2) R)) =
      MvPolynomial.X a₀ * MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) +
        MvPolynomial.X a₁ * MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) := by
    change (∑ a : {a : ULift.{u} (Fin 2) // a ∈ F i₀}, _) = _
    rw [Fintype.sum_equiv e _ (fun i =>
      MvPolynomial.X (⟨i₀, e.symm i⟩ : FormalVariable (basisInputs (R := R) 2) F) *
        MvPolynomial.C (MvPolynomial.X i : MvPolynomial (Fin 2) R)) (by
          intro a
          simp only [Equiv.symm_apply_apply]
          rfl), Fin.sum_univ_two]
  have hc : (linearExampleCoordinates 2).toRingHom (MvPolynomial.coeff m
      (formalResidual (linearExampleOperations 2) (linearExampleSetOperations 2)
        linearExampleQuantities L G PUnit.unit γ F)) =
        2 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 := by
    rw [← MvPolynomial.coeff_map]
    erw [residual_square]
    rw [hsum]
    exact squared_linear_mixed_coefficient a₀ a₁ hne _ _
  rw [← hc]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨PUnit.unit, γ, F, m, rfl⟩)

/-- The original idempotence AST retains every formal-input coefficient. -/
private theorem residual_idempotent (d : ℕ)
    (γ : {γ // γ ∈ (linearIdempotentLaws (R := R) d).allowedSets PUnit.unit})
    (F : FormalSupport (basisInputs (R := R) d)) :
    MvPolynomial.map (linearExampleCoordinates d).toRingHom
      (formalResidual (linearExampleOperations d) (linearExampleSetOperations d)
        linearExampleQuantities (linearIdempotentLaws d) (fun _ => basisInputs d)
        PUnit.unit γ F) =
      (∑ a ∈ (F ⟨0, by decide⟩).attach,
        MvPolynomial.X (⟨(⟨0, by decide⟩ : Fin linearExampleInputs.moduleArity), a⟩ : FormalVariable (basisInputs (R := R) d) F) *
          MvPolynomial.C (MvPolynomial.X a.val.down)) ^ 2 -
      ∑ a ∈ (F ⟨0, by decide⟩).attach,
        MvPolynomial.X (⟨(⟨0, by decide⟩ : Fin linearExampleInputs.moduleArity), a⟩ : FormalVariable (basisInputs (R := R) d) F) *
          MvPolynomial.C (MvPolynomial.X a.val.down) := by
  classical
  simp [formalResidual, linearIdempotentLaws, linearExampleApplication,
    ScalarLawTerm.eval, ModuleInputTerm.eval, extendedQuantity,
    map_sum, basisInputs, linearExampleCoordinates_ι_basis, pow_two]

/-- Every coefficient of the actual rank-one idempotence residual lies in the coordinate ideal. -/
private theorem rankOne_upper :
    (residualIdeal (linearExampleOperations (R := R) 1) (linearExampleSetOperations 1)
      linearExampleQuantities (linearIdempotentLaws 1) (fun _ => basisInputs 1)).map
        (linearExampleCoordinates 1).toRingHom ≤ Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
  classical
  let J : Ideal (MvPolynomial (Fin 1) R) := Ideal.span {MvPolynomial.X (0 : Fin 1)}
  have ht : MvPolynomial.X (0 : Fin 1) ∈ J := Ideal.subset_span (Set.mem_singleton _)
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro a ⟨l, γ, F, m, rfl⟩
  cases l
  change (linearExampleCoordinates 1).toRingHom (MvPolynomial.coeff m _) ∈ J
  rw [← MvPolynomial.coeff_map (linearExampleCoordinates 1).toRingHom]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← MvPolynomial.coeff_map (Ideal.Quotient.mk J)]
  have hres := residual_idempotent (R := R) 1 γ F
  have hz : MvPolynomial.map (Ideal.Quotient.mk J)
      (MvPolynomial.map (linearExampleCoordinates 1).toRingHom
        (formalResidual (linearExampleOperations 1) (linearExampleSetOperations 1)
          linearExampleQuantities (linearIdempotentLaws 1) (fun _ => basisInputs 1)
          PUnit.unit γ F)) = 0 := by
    rw [hres]
    simp only [map_sub, map_pow, map_sum, map_mul, MvPolynomial.map_X]
    have hzero : ∀ i : Fin 1, Ideal.Quotient.mk J (MvPolynomial.X i) = 0 := by
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
    have hs : (∑ x ∈ (F (⟨0, by decide⟩ : Fin linearExampleInputs.moduleArity)).attach,
        MvPolynomial.X (⟨(⟨0, by decide⟩ : Fin linearExampleInputs.moduleArity), x⟩ :
          FormalVariable (basisInputs (R := R) 1) F) *
        MvPolynomial.map (Ideal.Quotient.mk J) (MvPolynomial.C (MvPolynomial.X x.val.down))) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [MvPolynomial.map_C, hzero, map_zero, mul_zero]
    apply sub_eq_zero.mpr
    have hp := congrArg (fun x : MvPolynomial (FormalVariable (basisInputs (R := R) 1) F)
      (MvPolynomial (Fin 1) R ⧸ J) => x ^ 2) hs
    exact (hp.trans (zero_pow (by decide : 2 ≠ 0))).trans hs.symm

  exact (congrArg (MvPolynomial.coeff m) hz).trans (MvPolynomial.coeff_zero _)

/-- The linear coefficient of the idempotence AST is the negative quantity coordinate. -/
private theorem abstract_linear_coefficient {V A : Type*} [CommRing A]
    (z : V) (t : A) (x : MvPolynomial V A)
    (hx : x = MvPolynomial.C t * MvPolynomial.X z) :
    MvPolynomial.coeff (Finsupp.single z 1) (x ^ 2 - x) = -t := by
  classical
  rw [hx]
  have hn : Finsupp.single z 1 + Finsupp.single z 1 ≠ (Finsupp.single z 1 : V →₀ ℕ) := by
    intro h
    have h' := congrArg (fun m => m z) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h'
    omega
  simp only [MvPolynomial.C_mul_X_eq_monomial, pow_two, MvPolynomial.monomial_mul,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hn, if_false, if_true, zero_sub]

/-- The full rank-one formal input recovers the coordinate from its linear residual coefficient. -/
private theorem rankOne_lower :
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ∈
    (residualIdeal (linearExampleOperations (R := R) 1) (linearExampleSetOperations 1)
      linearExampleQuantities (linearIdempotentLaws 1) (fun _ => basisInputs 1)).map
        (linearExampleCoordinates 1).toRingHom := by
  classical
  let L := linearIdempotentLaws (R := R) 1
  let G : ∀ l : L.Law, InputGenerators (linearExampleCarriers (R := R) 1) (L.inputs l) :=
    fun _ => basisInputs 1
  let I : Ideal (MvPolynomial (Fin 1) R) :=
    (residualIdeal (linearExampleOperations 1) (linearExampleSetOperations 1)
      linearExampleQuantities L G).map (linearExampleCoordinates 1).toRingHom
  let F : FormalSupport (basisInputs (R := R) 1) :=
    fun _ => (Finset.univ : Finset (ULift.{u} (Fin 1)))
  let i₀ : Fin linearExampleInputs.{u}.moduleArity := ⟨0, by decide⟩
  let e : {a : ULift.{u} (Fin 1) // a ∈ F i₀} ≃ Fin 1 := {
    toFun := fun a => a.val.down
    invFun := fun i => ⟨ULift.up i, by exact Finset.mem_univ _⟩
    left_inv := by intro a; apply Subtype.ext; exact ULift.up_down a.val
    right_inv := fun _ => rfl }
  let z : FormalVariable (basisInputs (R := R) 1) F := ⟨i₀, e.symm 0⟩
  let γ : {γ // γ ∈ L.allowedSets PUnit.unit} := ⟨fun i => Fin.elim0 i, Set.mem_univ _⟩
  let m := Finsupp.single z 1
  have hsum : (∑ a ∈ (F i₀).attach,
      MvPolynomial.X (⟨i₀, a⟩ : FormalVariable (basisInputs (R := R) 1) F) *
        MvPolynomial.C (MvPolynomial.X a.val.down : MvPolynomial (Fin 1) R)) =
      MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) * MvPolynomial.X z := by
    change (∑ a : {a : ULift.{u} (Fin 1) // a ∈ F i₀}, _) = _
    rw [Fintype.sum_equiv e _ (fun i =>
      MvPolynomial.X (⟨i₀, e.symm i⟩ : FormalVariable (basisInputs (R := R) 1) F) *
        MvPolynomial.C (MvPolynomial.X i : MvPolynomial (Fin 1) R)) (by
          intro a
          simp only [Equiv.symm_apply_apply]
          rfl), Fin.sum_univ_one]
    exact mul_comm _ _
  have hc : (linearExampleCoordinates 1).toRingHom (MvPolynomial.coeff m
      (formalResidual (linearExampleOperations 1) (linearExampleSetOperations 1)
        linearExampleQuantities L G PUnit.unit γ F)) = -MvPolynomial.X (0 : Fin 1) := by
    rw [← MvPolynomial.coeff_map]
    erw [residual_idempotent]
    exact abstract_linear_coefficient z (MvPolynomial.X (0 : Fin 1)) _ hsum
  have ht : -MvPolynomial.X (0 : Fin 1) ∈ I := by
    rw [← hc]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨PUnit.unit, γ, F, m, rfl⟩)
  simpa only [neg_neg] using I.neg_mem ht



/-- Section 6.5 rank-one calculation for the actual written Law: taking
every polynomial input coefficient yields `(t)`, including its linear term. -/
theorem linearIdempotent_residualIdeal :
    (residualIdeal (linearExampleOperations (R := R) 1) (linearExampleSetOperations 1)
      (linearExampleQuantities (R := R)) (linearIdempotentLaws 1)
      (fun _ => canonicalInputGenerators linearExampleInputs)).map
        (linearExampleCoordinates 1).toRingHom = Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
  classical
  rw [residualIdeal_generators_independent (linearExampleOperations 1) (linearExampleSetOperations 1)
    linearExampleQuantities (linearIdempotentLaws (R := R) 1)
    (fun _ => canonicalInputGenerators linearExampleInputs) (fun _ => basisInputs 1)
    (fun _ => canonicalInputGenerators_spans _) (fun _ => basisInputs_spans 1)]
  apply le_antisymm (rankOne_upper (R := R))
  apply Ideal.span_le.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact rankOne_lower (R := R)

/-- Primitive declaration of a designated section: a nullary operation,
linearized as a map `𝒪 → E`, independent of every frame choice. -/
def sectionExampleSignature : PrimitiveLinearSignature PUnit.{u+1} PEmpty.{u+1} where
  Symbol := PUnit
  source _ := .scalar
  target _ := .module PUnit.unit

/-- The quantity of the designated-section example is linear on its carrier. -/
def sectionExampleQuantities : QuantitySignature R PUnit.{u+1} PEmpty.{u+1} sectionExampleSignature where
  Quantity := PUnit
  type _ := {
    relations := .sum PEmpty PEmpty.elim
    generators := .module PUnit.unit
    differential := .zero _ _ }

/-- The primitive carrier is the specified module, rather than a framed copy. -/
def sectionExampleCarriers (M : ModuleCat.{u} R) : AffineCarriers R PUnit.{u+1} PEmpty.{u+1} where
  moduleCarrier _ := M
  setCarrier := PEmpty.elim

/-- The actual primitive section is interpreted as scalar multiplication by c. -/
def sectionExampleOperations (M : ModuleCat.{u} R) (c : M) :
    PrimitiveLinearInterpretation (sectionExampleCarriers M) sectionExampleSignature where
  map _ := LinearMap.toSpanSingleton R M c

/-- The designated-section Law has no externally supplied input variables. -/
def sectionExampleInputs : LawInputs PUnit.{u+1} PEmpty.{u+1} where
  moduleArity := 0
  moduleType := Fin.elim0
  setArity := 0
  setType := Fin.elim0

/-- The written term applies the quantity to the declared primitive section. -/
def sectionExampleApplication : ScalarLawTerm linearExampleSetSignature sectionExampleInputs
    (sectionExampleQuantities (R := R)) :=
  .quantity PUnit.unit (.linear (.primitive PUnit.unit) (.scalar 1))

/-- The legitimate Law q(c)=1 in the primitive syntax of Definition 6.9. -/
def sectionExampleLaws (M : ModuleCat.{u} R) :
    QuantityLawPresentation (sectionExampleCarriers M) linearExampleSetSignature
      (sectionExampleQuantities (R := R)) where
  Law := PUnit
  inputs _ := sectionExampleInputs
  allowedSets _ := Set.univ
  left _ := sectionExampleApplication
  right _ := .scalar 1

/-- Interpret an independently given linear quantity through its original type. -/
def sectionExampleCandidate (M : ModuleCat.{u} R) (c : M) (q : M →ₗ[R] R) :
    QuantityCandidate (sectionExampleOperations M c) (sectionExampleQuantities (R := R)) R := by
  classical
  let f : ∀ i : PUnit.{u+1},
      (sectionExampleQuantities (R := R)).type i |>.module (sectionExampleCarriers M)
        (sectionExampleOperations M c) →ₗ[R] R := fun i =>
    (((sectionExampleQuantities (R := R)).type i).differential.eval
      (sectionExampleOperations M c)).range.liftQ q (by
        apply LinearMap.range_le_ker_iff.mpr
        simp [sectionExampleQuantities, LinearExpression.eval])
  exact DFinsupp.lsum R f

/-- Set operations are absent from the designated-section example. -/
def sectionExampleSetOperations (M : ModuleCat.{u} R) :
    PrimitiveSetInterpretation (sectionExampleCarriers M) linearExampleSetSignature where
  map o := PEmpty.elim o

/-- The independent semantics of the written designated-section Law is
precisely q(c)=1, including every further coefficient algebra. -/
theorem sectionExample_holds_iff (M : ModuleCat.{u} R) (c : M) (q : M →ₗ[R] R) :
    (sectionExampleLaws M).UniversallyHolds (sectionExampleOperations M c)
      (sectionExampleSetOperations M) sectionExampleQuantities (sectionExampleCandidate M c q) ↔ q c = 1 := by
  classical
  have hgen (x : M) : sectionExampleCandidate M c q
      (quantityGenerator (sectionExampleOperations M c) sectionExampleQuantities PUnit.unit x) = q x := by
    dsimp only [sectionExampleCandidate, quantityGenerator, LinearMap.comp]
    change (DFinsupp.lsum R _) (DFinsupp.single (β := fun i =>
      ((sectionExampleQuantities (R := R)).type i).module (sectionExampleCarriers M)
        (sectionExampleOperations M c)) PUnit.unit
      ((((sectionExampleQuantities (R := R)).type PUnit.unit).differential.eval
        (sectionExampleOperations M c)).range.mkQ x)) = q x
    rw [DFinsupp.lsum_single]
    rfl
  have heval (A : Type u) [CommRing A] [Algebra R A]
      (v : ActualLawInput (sectionExampleCarriers M) sectionExampleInputs A) :
      sectionExampleApplication.eval (sectionExampleOperations M c)
        (sectionExampleSetOperations M) sectionExampleQuantities A
        ((Algebra.linearMap R A).comp (sectionExampleCandidate M c q)) v = algebraMap R A (q c) := by
    simp [sectionExampleApplication, ScalarLawTerm.eval, ModuleInputTerm.eval,
      extendedQuantity, sectionExampleOperations, LinearExpression.eval]
    exact (congrArg (fun x : M => algebraMap R A (sectionExampleCandidate M c q
      (quantityGenerator (sectionExampleOperations M c) sectionExampleQuantities PUnit.unit x)))
      (LinearMap.toSpanSingleton_apply_one R M c)).trans (congrArg (algebraMap R A) (hgen c))
  constructor
  · intro h
    let v : ActualLawInput (sectionExampleCarriers M) sectionExampleInputs R :=
      ((fun i => Fin.elim0 i), (fun i => Fin.elim0 i))
    have he := h R PUnit.unit v (Set.mem_univ _)
    change sectionExampleApplication.eval _ _ _ _ _ v = 1 at he
    rw [heval] at he
    exact he
  · intro h A _ _ l v hv
    change sectionExampleApplication.eval _ _ _ _ _ v = algebraMap R A (algebraMap R R 1)
    rw [heval, h, map_one, map_one]
    exact (map_one (algebraMap R A)).symm

/-- Section 6.5: a structure isomorphism carrying the declared section
preserves the original written Law in both directions. -/
theorem sectionExample_holds_transport (M N : ModuleCat.{u} R) (h : M ≃ₗ[R] N)
    (c : M) (c' : N) (hc : h c = c') (q : N →ₗ[R] R) :
    (sectionExampleLaws M).UniversallyHolds (sectionExampleOperations M c)
      (sectionExampleSetOperations M) sectionExampleQuantities
        (sectionExampleCandidate M c (q.comp h.toLinearMap)) ↔
    (sectionExampleLaws N).UniversallyHolds (sectionExampleOperations N c')
      (sectionExampleSetOperations N) sectionExampleQuantities (sectionExampleCandidate N c' q) := by
  rw [sectionExample_holds_iff, sectionExample_holds_iff]
  change q (h c) = 1 ↔ q c' = 1
  rw [hc]

end SHIGURE.StackQuantities
