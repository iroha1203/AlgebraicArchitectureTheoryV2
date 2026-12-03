import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityModel

/-! # Agreement of the canonical quantity row with its genuine Part II native projection -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open SHIGURE.StackQuantities
open scoped TensorProduct
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {kind : Fin D.primitiveCount → Bool} {n : ℕ} {Γ : Fin n → Fin D.carrierCount}
variable {T : Type u} [CommRing T] [Algebra R T]

/-- In the diagram of an original native model, the result of every vector word is
the coordinates of the value of its actual Part II module term. -/
theorem Word.run_native {s} (e : Word D k kind Γ s) (M : Model D kind k R) (A : SemanticData D R)
    (x : ∀ i, Fin (D.rank (Γ i)) → T) (j : Fin (D.rank s)) :
    e.run (algebraMap k R) (M.realize A) x j =
      ((M.basis s).baseChange T).equivFun (e.native.eval M.operators M.setOps T (M.assignment x)) j := by
  induction e with
  | var i =>
    exact (congrFun (((M.basis (Γ i)).baseChange T).equivFun.apply_symm_apply (x i)) j).symm
  | app f args ih =>
    have notQuantity : ¬kind f.val = true := fun h => Bool.false_ne_true (f.property.symm.trans h)
    have arg (i : Fin (D.arity f.val)) :
        ((M.basis (D.input f.val i)).baseChange T).equivFun.symm
            (fun j => (args i).run (algebraMap k R) (M.realize A) x j) =
          (args i).native.eval M.operators M.setOps T (M.assignment x) := by
      rw [funext (ih i)]
      exact ((M.basis (D.input f.val i)).baseChange T).equivFun.symm_apply_apply _
    let symbol : (signature D kind).Symbol := ULift.up f
    change M.value f.val j (fun i => (args i.1).run (algebraMap k R) (M.realize A) x i.2) =
      ((M.basis (D.output f.val)).baseChange T).equivFun
        ((M.operators.map symbol).baseChange T
          ((tuple (D.input f.val) (fun i => (args i).native)).eval M.operators M.setOps T
            (M.assignment x))) j
    rw [Model.value, dif_neg notQuantity, M.tuple_eval, funext arg]
  | zero s =>
    simp [Word.run, Word.native, ModuleInputTerm.eval, LinearExpression.eval]
  | plus a b ha hb =>
    simp only [Word.run, Word.native, ModuleInputTerm.eval, map_add, Pi.add_apply, ha, hb]
  | scale a t ht =>
    simp only [Word.run, Word.native, ModuleInputTerm.eval, LinearExpression.eval, LinearMap.baseChange_smul,
      LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, ht]
    rw [← IsScalarTower.algebraMap_smul T (algebraMap k R a), map_smul]
    rfl

/-- No primitive-evaluation compatibility is assumed. The original declared quantity
and all its nested operators are taken from the same native model. -/
theorem Source.run_native (e : Source D k kind Γ) (M : Model D kind k R) (A : SemanticData D R)
    (x : ∀ i, Fin (D.rank (Γ i)) → T) :
    e.run (algebraMap k R) (M.realize A) x =
      e.native.eval M.operators M.setOps (quantities D k kind) T
        ((Algebra.linearMap R T).comp M.values) (M.assignment x) := by
  induction e with
  | scalar a => rfl
  | quantity p args =>
    have arg (i : Fin (D.arity p.val.1)) :
        ((M.basis (D.input p.val.1 i)).baseChange T).equivFun.symm
            (fun j => (args i).run (algebraMap k R) (M.realize A) x j) =
          (args i).native.eval M.operators M.setOps T (M.assignment x) := by
      rw [funext (fun j => (args i).run_native M A x j)]
      exact ((M.basis (D.input p.val.1 i)).baseChange T).equivFun.symm_apply_apply _
    let symbol : (quantities D k kind).Quantity := ULift.up p
    change M.value p.val.1 p.val.2 (fun i => (args i.1).run (algebraMap k R) (M.realize A) x i.2) =
      extendedQuantity M.operators (quantities D k kind) T ((Algebra.linearMap R T).comp M.values)
        symbol ((tuple (D.input p.val.1) (fun i => (args i).native)).eval M.operators M.setOps T
          (M.assignment x))
    rw [Model.value, dif_pos p.property.1, M.tuple_eval, funext arg]
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

/-- The row consumed by the actual canonical scalar assembly recognizes exactly the
original native Law on all modules and coefficient extensions of this genuine model. -/
theorem Law.compile_native_iff (l : Law D k kind) (M : Model D kind k R) (A : SemanticData D R) :
    l.compile.Holds (algebraMap k R) (M.realize A) ↔
      ∀ (T : Type u) [CommRing T] [Algebra R T] (v : ActualLawInput M.carriers (inputs l.ctx) T),
        l.lhs.native.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v =
        l.rhs.native.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v := by
  rw [l.compile_holds_iff]
  constructor
  · intro h T _ _ v
    obtain ⟨x, rfl⟩ := (M.assignment_bijective (T := T) l.ctx).surjective v
    exact (l.lhs.run_native M A x).symm.trans ((h T x).trans (l.rhs.run_native M A x))
  · intro h T _ _ x
    rw [l.lhs.run_native, l.rhs.run_native]
    exact h T _

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
