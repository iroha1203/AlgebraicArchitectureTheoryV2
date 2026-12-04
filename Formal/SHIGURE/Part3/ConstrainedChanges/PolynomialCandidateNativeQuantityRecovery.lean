import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReconstructedQuantityModel
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityBaseChange

/-! # Native scalar evaluation on the given polynomial candidate -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
open SHIGURE.StackQuantities SHIGURE.SemanticChanges
open DeclaredQuantity
open scoped TensorProduct BigOperators
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {kind : Fin D.primitiveCount → Bool}
variable (A : SemanticData D R) (hq : ∀ f, kind f = true → D.fixedSort (D.output f))
variable {T : Type u} [CommRing T] [Algebra R T]

private def modelOnCoordinates
    (ops : PrimitiveLinearInterpretation (carriers D R) (signature D kind))
    (values : QuantityCandidate ops (quantities D k kind) R)
    (fixed : ∀ f, kind f = true → D.fixedSort (D.output f)) : Model D kind k R :=
  ⟨carriers D R, fun _ => Pi.basisFun R _, ops, values, fixed⟩

private theorem coordinate_bundle_on
    (ops : PrimitiveLinearInterpretation (carriers D R) (signature D kind))
    (values : QuantityCandidate ops (quantities D k kind) R)
    (fixed : ∀ f, kind f = true → D.fixedSort (D.output f))
    {n : ℕ} (a : Fin n → Fin D.carrierCount) (b : (i : Fin n) → Fin (D.rank (a i)))
    (x : ∀ i, Fin (D.rank (a i)) → T) :
    let M := modelOnCoordinates ops values fixed
    extend (tensorCoordinate a b)
        (M.bundle a (fun i => ((M.basis (a i)).baseChange T).equivFun.symm (x i))) =
      ∏ i, x i (b i) := by
  let M := modelOnCoordinates ops values fixed
  change extend (tensorCoordinate a b)
      (M.bundle a (fun i => ((M.basis (a i)).baseChange T).equivFun.symm (x i))) = _
  induction n with
  | zero =>
    change (1 : T) * algebraMap R T 1 = _
    simp
  | succ n ih =>
    let aTail (i : Fin n) := a i.succ
    let bTail (i : Fin n) : Fin (D.rank (aTail i)) := b i.succ
    let headBasis := (Pi.basisFun R (Fin (D.rank (a 0)))).baseChange T
    let head : T ⊗[R] (Fin (D.rank (a 0)) → R) := headBasis.equivFun.symm (x 0)
    let tail : T ⊗[R] (domain D aTail).interpret (carriers D R) :=
      M.bundle aTail (fun i => ((M.basis (aTail i)).baseChange T).equivFun.symm (x i.succ))
    let φ : (Fin (D.rank (a 0)) → R) →ₗ[R] R := LinearMap.proj (b 0)
    let ψ := tensorCoordinate (R := R) aTail bTail
    have hhead : extend φ head = x 0 (b 0) :=
      (extend_coordinate (s := a 0) (b 0) head).trans
        (congrFun (headBasis.equivFun.apply_symm_apply (x 0)) (b 0))
    have htail : extend ψ tail = ∏ i : Fin n, x i.succ (b i.succ) :=
      ih aTail bTail (fun i => x i.succ)
    rw [Fin.prod_univ_succ]
    change extend (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ φ ψ))
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R T (Fin (D.rank (a 0)) → R)
        ((domain D aTail).interpret (carriers D R))).symm (head ⊗ₜ[T] tail)) = _
    exact (extend_tensor φ ψ head tail).trans (congrArg₂ (· * ·) hhead htail)

/-- On a bundled tuple of vectors, the extended tensor-coordinate functional returns the product of
the selected vector coordinates. -/
theorem coordinate_bundle {n : ℕ} (a : Fin n → Fin D.carrierCount) (b : (i : Fin n) → Fin (D.rank (a i)))
    (x : ∀ i, Fin (D.rank (a i)) → T) :
    let M := reconstructed (k := k) A hq
    extend (tensorCoordinate a b)
        (M.bundle a (fun i => ((M.basis (a i)).baseChange T).equivFun.symm (x i))) =
      ∏ i, x i (b i) :=
  coordinate_bundle_on (operators A) (quantitiesAt A) hq a b x

private theorem native_quantity (p : (quantities D k kind).Quantity)
    (v : T ⊗[R] (domain D (D.input p.down.val.1)).interpret (carriers D R)) :
    extendedQuantity (operators A) (quantities D k kind) T
      ((Algebra.linearMap R T).comp (quantitiesAt A)) p v =
        extend (tensorOutput A p.down.val.1 p.down.val.2) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
    change a * algebraMap R T (quantitiesAt A (quantityGenerator (operators A) (quantities D k kind) p m)) = _
    rw [quantitiesAt_generator,extend_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

private theorem native_operator (p : (signature.{u} D kind).Symbol)
    (v : T ⊗[R] (domain D (D.input p.down.val)).interpret (carriers D R)) (j : Fin (D.rank (D.output p.down.val))) :
    ((Pi.basisFun R (Fin (D.rank (D.output p.down.val)))).baseChange T).equivFun
      (((operators A).map p).baseChange T v) j = extend (tensorOutput A p.down.val j) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [LinearMap.baseChange_tmul, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Pi.basisFun_repr, extend_tmul, Algebra.smul_def]
    change algebraMap R T (tensorOutput A p.down.val j m) * a = _
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]

/-- For the model genuinely constructed from the candidate, the native value
on every coefficient extension is the basis interpolation of the same candidate. -/
theorem value_eq_interpolate (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f)))
    (x : D.InputCoordinate f → T) :
    (reconstructed (k := k) A hq).value f j x = interpolate A f T (fun i z => x ⟨i,z⟩) j := by
  let M := reconstructed (k := k) A hq
  let v : T ⊗[R] (domain D (D.input f)).interpret (carriers D R) :=
    M.bundle (D.input f) (fun i => ((M.basis (D.input f i)).baseChange T).equivFun.symm (fun z => x ⟨i, z⟩))
  have value : M.value f j x = extend (tensorOutput A f j) v := by
    by_cases h : kind f = true
    · let p : (quantities D k kind).Quantity := ⟨⟨⟨f, j⟩, h, hq f h⟩⟩
      rw [Model.value, dif_pos h]
      exact native_quantity A p v
    · let p : (signature D kind).Symbol := ⟨⟨f, Bool.eq_false_iff.mpr h⟩⟩
      rw [Model.value, dif_neg h]
      exact native_operator A p v j
  rw [value, extend_output, interpolate_apply]
  apply Finset.sum_congr rfl
  intro b _
  have base := (A.primitive f j).natural (Algebra.ofId R T) (basis f b)
  have mapBasis : (fun z => algebraMap R T (basis (T := R) f b z)) = basis (T := T) f b := by
    funext z
    simp only [basis,apply_ite (algebraMap R T),map_one,map_zero]
  change algebraMap R T ((A.primitive f j).run (basis f b)) =
    (A.primitive f j).run (fun z => algebraMap R T (basis f b z)) at base
  rw [mapBasis] at base
  have coordinate : extend (tensorCoordinate (D.input f) b) v = ∏ i, x ⟨i, b i⟩ :=
    coordinate_bundle (k := k) A hq (D.input f) b (fun i z => x ⟨i, z⟩)
  rw [base, coordinate]
  exact mul_comm _ _

/-- Recovery is an equality on the candidate's actual natural operations at every
algebra; state maps, frames and parameters are retained by construction. -/
theorem realize_eq (typed : ∀ f, Multilinear A f) :
    (reconstructed (k := k) A hq).realize A = A := by
  apply SemanticData.ext
  · funext f j
    apply NaturalScalarOperation.ext
    funext T _ _ x
    exact (value_eq_interpolate (k := k) A hq f j x).trans
      (congrFun ((interpolate_eq_iff A f).mpr (typed f) T (fun i z => x ⟨i,z⟩)) j)
  all_goals rfl

/-- Independent interpretation of the raw, unnormalized Part II syntax on the
native model reconstructed from the same candidate, at every base change and original input. -/
def RawHolds (l : NativeLaw D k kind) : Prop :=
  let M := reconstructed (k := k) A hq
  ∀ (T : Type u) [CommRing T] [Algebra R T] (v : ActualLawInput M.carriers (inputs l.ctx) T),
    l.lhs.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v =
    l.rhs.eval M.operators M.setOps (quantities D k kind) T ((Algebra.linearMap R T).comp M.values) v

/-- If the primitives are multilinear, the compiled Law holds at the original natural data exactly
when the raw native Law holds in the reconstructed quantity model. -/
theorem raw_iff (typed : ∀ f, Multilinear A f) (l : NativeLaw D k kind) :
    l.declared.compile.Holds (algebraMap k R) A ↔ RawHolds A hq l := by
  have H := l.compile_native_iff (reconstructed (k := k) A hq) A
  rw [realize_eq A hq typed] at H
  exact H

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
