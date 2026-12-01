import Formal.SHIGURE.Part2.Realizations.TensorExpressions

/-!
# Structural equality of tensor programs

Flattening a tensor shape remembers the individual typed input positions, including
the empty list and all repeated sorts. A structural comparison computes a bijection
of positions. Equality of these computed bijections makes the canonical structural
equations available without an externally supplied semantic equality.
-/

universe u
namespace SHIGURE.SemanticChanges.TensorTheory
variable {k : Type u} {S : Signature.{u}}

/-- Positions of atomic factors, after erasing parentheses and unit objects. -/
def Ports {K : Type u} : TensorShape K → Type u
  | .unit => PEmpty
  | .sort _ => PUnit
  | .arguments Γ => TensorPosition Γ
  | .tensor X Y => Ports X ⊕ Ports Y

/-- Setting 7.1: the empty tensor context has no input positions; this equivalence handles its unit shape without a state witness. -/
private def emptyPorts {K : Type u} : PEmpty.{u+1} ≃ TensorPosition ([] : List K) where
  toFun x := nomatch x
  invFun x := nomatch x.2
  left_inv x := nomatch x
  right_inv x := nomatch x.2

/-- Setting 7.1: identify the unique unary tensor port with its list position, retaining the declared sort. -/
private def singlePort {K : Type u} (s : K) : PUnit.{u+1} ≃ TensorPosition [s] where
  toFun _ := ⟨s, .here⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_,i⟩
    cases i with
    | here => rfl
    | there i => exact nomatch i

/-- Structural expressions act by the exact named permutations. An operation, scalar,
sum or zero is not a pure rearrangement of factors. -/
def wiring : {X Y : TensorShape S.SortType} → TensorExpression k S X Y → Option (Ports X ≃ Ports Y)
  | _, _, .id _ => some (Equiv.refl _)
  | _, _, .zero _ _ => none
  | _, _, .total _ => none
  | _, _, .quantity _ => none
  | _, _, .swap _ _ => some (Equiv.sumComm _ _)
  | _, _, .assoc _ _ _ => some (Equiv.sumAssoc _ _ _)
  | _, _, .assocInv _ _ _ => some (Equiv.sumAssoc _ _ _).symm
  | _, _, .leftUnit _ => some (Equiv.emptySum PEmpty _)
  | _, _, .leftUnitInv _ => some (Equiv.emptySum PEmpty _).symm
  | _, _, .rightUnit _ => some (Equiv.sumEmpty _ PEmpty)
  | _, _, .rightUnitInv _ => some (Equiv.sumEmpty _ PEmpty).symm
  | _, _, .emptyArguments => some emptyPorts
  | _, _, .emptyArgumentsInv => some emptyPorts.symm
  | _, _, .singleArgument s => some (singlePort s)
  | _, _, .singleArgumentInv s => some (singlePort s).symm
  | _, _, .permuteArguments e _ => some e
  | _, _, .combineArguments e _ => some e
  | _, _, .splitArguments e _ => some e.symm
  | _, _, .comp a b => do return (← wiring a).trans (← wiring b)
  | _, _, .tensor a b => do return Equiv.sumCongr (← wiring a) (← wiring b)
  | _, _, .add _ _ => none
  | _, _, .smul _ _ => none

/-- A routing certificate is checked on the structural syntax itself. -/
def SameWiring {X Y : TensorShape S.SortType} (a b : TensorExpression k S X Y) : Prop :=
  ∃ w, wiring a = some w ∧ wiring b = some w

open scoped TensorProduct

/-- A generating tensor with each atomic factor selected by its port label. -/
private noncomputable def pure [CommRing k] (A : TensorStructure k S) {Q : Type u}
    (x : ∀ s, Q → A.carrier s) : (X : TensorShape S.SortType) → (Ports X → Q) → X.module A
  | .unit, _ => (1 : k)
  | .sort s, l => x s (l PUnit.unit)
  | .arguments Γ, l => PiTensorProduct.tprod k (fun i : TensorPosition Γ => x i.1 (l i))
  | .tensor X Y, l => pure A x X (l ∘ Sum.inl) ⊗ₜ[k] pure A x Y (l ∘ Sum.inr)

/-- The entry family respects equality transport of its declared sort. -/
private theorem cast_entry [CommRing k] (A : TensorStructure k S) {Q : Type u}
    (x : ∀ s, Q → A.carrier s) {s t : S.SortType} (h : s = t) (q : Q) :
    cast (congrArg (fun a => (A.carrier a : Type u)) h) (x s q) = x t q := by
  cases h
  rfl

/-- The argument permutation acts on generating tensors by reindexing labels. -/
private theorem permutation_pure [CommRing k] (A : TensorStructure k S) {Q : Type u}
    (x : ∀ s, Q → A.carrier s) {Γ Δ : List S.SortType}
    (e : TensorPosition Γ ≃ TensorPosition Δ) (sorts : ∀ i, i.1 = (e i).1)
    (l : TensorPosition Δ → Q) :
    (TensorExpression.permuteArguments e sorts).eval A
      (pure A x (.arguments Γ) (l ∘ e)) = pure A x (.arguments Δ) l := by
  rw [pure, TensorExpression.eval_permuteArguments_tprod]
  congr 1
  funext j
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact cast_entry A x ((sorts (e.symm j)).trans (congrArg Sigma.fst (e.apply_symm_apply j))) (l j)

/-- Combining argument blocks acts on generating tensors by the given wiring. -/
private theorem combine_pure [CommRing k] (A : TensorStructure k S) {Q : Type u}
    (x : ∀ s, Q → A.carrier s) {Γ Δ Θ : List S.SortType}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1)
    (l : TensorPosition Θ → Q) :
    combineArgumentsEquiv A e sorts
      (pure A x (.tensor (.arguments Γ) (.arguments Δ)) (l ∘ e)) =
        pure A x (.arguments Θ) l := by
  simp only [pure]
  rw [combineArgumentsEquiv_tprod]
  congr 1
  funext j
  have hval (i : TensorPosition Γ ⊕ TensorPosition Δ) :
      Sum.rec (motive := fun i => A.carrier (Sum.elim Sigma.fst Sigma.fst i))
        (fun p => x p.1 (l (e (Sum.inl p))))
        (fun p => x p.1 (l (e (Sum.inr p)))) i =
      x (Sum.elim Sigma.fst Sigma.fst i) (l (e i)) := by
    cases i <;> rfl
  simp only [Function.comp_apply, hval, Equiv.apply_symm_apply]
  exact cast_entry A x ((sorts (e.symm j)).trans (congrArg Sigma.fst (e.apply_symm_apply j))) (l j)

/-- Every structural expression routes generating tensors by its computed wiring. -/
private theorem wiring_pure [CommRing k] (A : TensorStructure k S) {Q : Type u}
    (x : ∀ s, Q → A.carrier s) {X Y : TensorShape S.SortType}
    (a : TensorExpression k S X Y) (w : Ports X ≃ Ports Y) (hw : wiring a = some w)
    (l : Ports Y → Q) : a.eval A (pure A x X (l ∘ w)) = pure A x Y l := by
  induction a with
  | id X => cases Option.some.inj hw; rfl
  | zero => cases hw
  | total => cases hw
  | quantity => cases hw
  | swap X Y =>
      cases Option.some.inj hw
      simp only [TensorExpression.eval, pure]
      rfl
  | assoc X Y Z =>
      cases Option.some.inj hw
      simp only [TensorExpression.eval, pure]
      rfl
  | assocInv X Y Z =>
      cases Option.some.inj hw
      simp only [TensorExpression.eval, pure]
      rfl
  | leftUnit X =>
      cases Option.some.inj hw
      change (TensorProduct.lid k (X.module A))
        ((1 : k) ⊗ₜ[k] pure A x X ((l ∘ Equiv.emptySum PEmpty (Ports X)) ∘ Sum.inr)) = _
      rw [TensorProduct.lid_tmul, one_smul]
      rfl
  | leftUnitInv X =>
      cases Option.some.inj hw
      simp only [TensorExpression.eval, pure]
      rfl
  | rightUnit X =>
      cases Option.some.inj hw
      change (TensorProduct.rid k (X.module A))
        (pure A x X ((l ∘ Equiv.sumEmpty (Ports X) PEmpty) ∘ Sum.inl) ⊗ₜ[k] (1 : k)) = _
      rw [TensorProduct.rid_tmul, one_smul]
      rfl
  | rightUnitInv X =>
      cases Option.some.inj hw
      simp only [TensorExpression.eval, pure]
      rfl
  | emptyArguments =>
      cases Option.some.inj hw
      letI : IsEmpty (TensorPosition ([] : List S.SortType)) := ⟨fun i => nomatch i.2⟩
      apply (PiTensorProduct.isEmptyEquiv (TensorPosition ([] : List S.SortType))).injective
      change (PiTensorProduct.isEmptyEquiv (TensorPosition ([] : List S.SortType)))
        ((PiTensorProduct.isEmptyEquiv (TensorPosition ([] : List S.SortType))).symm (1 : k)) =
          (PiTensorProduct.isEmptyEquiv (TensorPosition ([] : List S.SortType)))
            (PiTensorProduct.tprod k _)
      rw [LinearEquiv.apply_symm_apply, PiTensorProduct.isEmptyEquiv_apply_tprod]
  | emptyArgumentsInv =>
      cases Option.some.inj hw
      letI : IsEmpty (TensorPosition ([] : List S.SortType)) := ⟨fun i => nomatch i.2⟩
      change (PiTensorProduct.isEmptyEquiv (TensorPosition ([] : List S.SortType)))
        (PiTensorProduct.tprod k _) = (1 : k)
      exact PiTensorProduct.isEmptyEquiv_apply_tprod _ _
  | singleArgument s =>
      cases Option.some.inj hw
      apply (singleArgumentEquiv A.carrier s).injective
      change (singleArgumentEquiv A.carrier s)
        ((singleArgumentEquiv A.carrier s).symm (x s (l (singlePort s PUnit.unit)))) =
          (singleArgumentEquiv A.carrier s) (PiTensorProduct.tprod k _)
      rw [LinearEquiv.apply_symm_apply, singleArgumentEquiv_tprod]
      rfl
  | singleArgumentInv s =>
      cases Option.some.inj hw
      change (singleArgumentEquiv A.carrier s) (PiTensorProduct.tprod k _) = x s (l PUnit.unit)
      rw [singleArgumentEquiv_tprod]
      rfl
  | permuteArguments e sorts =>
      cases Option.some.inj hw
      exact permutation_pure A x e sorts l
  | combineArguments e sorts =>
      cases Option.some.inj hw
      exact combine_pure A x e sorts l
  | splitArguments e sorts =>
      cases Option.some.inj hw
      apply (combineArgumentsEquiv A e sorts).injective
      change combineArgumentsEquiv A e sorts ((combineArgumentsEquiv A e sorts).symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      have hl : (l ∘ e.symm) ∘ e = l := by
        funext i
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      simpa only [hl] using (combine_pure A x e sorts (l ∘ e.symm)).symm
  | comp a b iha ihb =>
      cases ha : wiring a with
      | none => simp only [wiring, ha] at hw; cases hw
      | some wa =>
          cases hb : wiring b with
          | none => simp only [wiring, ha, hb] at hw; cases hw
          | some wb =>
              simp only [wiring, ha, hb] at hw
              have he : wa.trans wb = w := Option.some.inj hw
              subst w
              change b.eval A (a.eval A _) = _
              rw [show pure A x _ (l ∘ (wa.trans wb)) = pure A x _ ((l ∘ wb) ∘ wa) from rfl,
                iha wa ha (l ∘ wb), ihb wb hb l]
  | tensor a b iha ihb =>
      cases ha : wiring a with
      | none => simp only [wiring, ha] at hw; cases hw
      | some wa =>
          cases hb : wiring b with
          | none => simp only [wiring, ha, hb] at hw; cases hw
          | some wb =>
              simp only [wiring, ha, hb] at hw
              have he : Equiv.sumCongr wa wb = w := Option.some.inj hw
              subst w
              simp only [TensorExpression.eval, pure]
              change a.eval A (pure A x _ ((l ∘ Sum.inl) ∘ wa)) ⊗ₜ[k]
                  b.eval A (pure A x _ ((l ∘ Sum.inr) ∘ wb)) = _
              rw [iha wa ha (l ∘ Sum.inl), ihb wb hb (l ∘ Sum.inr)]
  | add => cases hw
  | smul => cases hw

/-- A common label universe contains a vector at each declared sort; other sorts give zero. -/
private noncomputable def entry [CommRing k] (A : TensorStructure k S) (s : S.SortType)
    (z : (t : S.SortType) × A.carrier t) : A.carrier s := by
  classical
  exact if h : z.1 = s then cast (congrArg (fun a => (A.carrier a : Type u)) h) z.2 else 0

/-- A label containing a vector recovers that vector at its declared sort. -/
private theorem entry_mk [CommRing k] (A : TensorStructure k S) (s : S.SortType)
    (v : A.carrier s) : entry A s ⟨s,v⟩ = v := by
  simp [entry]

/-- Generating tensors detect equality of linear maps for every tensor shape. -/
private theorem pure_ext [CommRing k] (A : TensorStructure k S)
    (X : TensorShape S.SortType) {M : Type u} [AddCommGroup M] [Module k M]
    (f g : X.module A →ₗ[k] M)
    (h : ∀ l, f (pure A (entry A) X l) = g (pure A (entry A) X l)) : f = g := by
  induction X with
  | unit =>
      apply LinearMap.ext
      intro r
      have h1 := h (fun z => nomatch z)
      change f (1 : k) = g (1 : k) at h1
      change k at r
      simpa only [← map_smul, smul_eq_mul, mul_one] using congrArg (r • ·) h1
  | sort s =>
      apply LinearMap.ext
      intro v
      simpa only [pure, entry_mk] using h (fun _ => ⟨s,v⟩)
  | arguments Γ =>
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro v
      simpa only [LinearMap.compMultilinearMap_apply, pure, entry_mk] using
        h (fun i => ⟨i.1, v i⟩)
  | tensor X Y ihX ihY =>
      apply TensorProduct.ext'
      intro v w
      have hX (ly : Ports Y → (s : S.SortType) × A.carrier s) :
          f (v ⊗ₜ[k] pure A (entry A) Y ly) = g (v ⊗ₜ[k] pure A (entry A) Y ly) := by
        have hh := ihX (f.comp ((TensorProduct.mk k (X.module A) (Y.module A)).flip
            (pure A (entry A) Y ly)))
          (g.comp ((TensorProduct.mk k (X.module A) (Y.module A)).flip
            (pure A (entry A) Y ly))) (fun lx => h (Sum.elim lx ly))
        exact LinearMap.congr_fun hh v
      have hh := ihY (f.comp (TensorProduct.mk k (X.module A) (Y.module A) v))
        (g.comp (TensorProduct.mk k (X.module A) (Y.module A) v)) hX
      exact LinearMap.congr_fun hh w

/-- Structural paths inducing identical permutations act identically on arbitrary modules. -/
theorem SameWiring.sound [CommRing k] {X Y : TensorShape S.SortType} {a b : TensorExpression k S X Y}
    (h : SameWiring a b) (A : TensorStructure k S) : a.eval A = b.eval A := by
  obtain ⟨w,ha,hb⟩ := h
  apply pure_ext A X
  intro l
  have ea := wiring_pure A (entry A) a w ha (l ∘ w.symm)
  have eb := wiring_pure A (entry A) b w hb (l ∘ w.symm)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using ea.trans eb.symm

end SHIGURE.SemanticChanges.TensorTheory
