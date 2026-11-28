import Formal.SHIGURE.Part2.Realizations.TensorRestriction

/-! # Signature renaming of written tensor Laws

The declaration direction in Chapter 3 and Definition 6.1 acts on the
actual typed expression syntax. Every argument comparison is induced by
the original position equivalence. Its interpretation is compared with
restriction of the primitive multilinear data.

## Implementation notes

Renaming is defined recursively on every syntax constructor. Dependent
arity equalities transport the primitive nodes; they do not introduce a
semantic Law preservation certificate.
-/

open CategoryTheory TensorProduct PiTensorProduct SHIGURE.TensorRealization
open scoped TensorProduct

universe u

noncomputable section

namespace SHIGURE

variable {K L : Type u}

/-- Rename every sort in a written tensor shape (Chapter 3 declaration maps). -/
def TensorShape.rename (f : K → L) : TensorShape K → TensorShape L
  | .unit => .unit
  | .sort s => .sort (f s)
  | .arguments Γ => .arguments (Γ.map f)
  | .tensor X Y => .tensor (X.rename f) (Y.rename f)

/-- Renaming argument positions preserves the renamed sort at each position. -/
theorem TensorPosition.mapEquiv_fst (f : K → L) (Γ : List K) (i : TensorPosition Γ) :
    (TensorPosition.mapEquiv f Γ i).1 = f i.1 :=
  congrArg Sigma.fst (TensorPosition.mapEquiv_apply f Γ i)

/-- The argument permutation written in a renamed signature. -/
def renamePositionEquiv (f : K → L) {Γ Δ : List K}
    (e : TensorPosition Γ ≃ TensorPosition Δ) :
    TensorPosition (Γ.map f) ≃ TensorPosition (Δ.map f) :=
  (TensorPosition.mapEquiv f Γ).symm.trans (e.trans (TensorPosition.mapEquiv f Δ))

/-- The renamed position permutation remains sort preserving. -/
theorem renamePositionEquiv_sorts (f : K → L) {Γ Δ : List K}
    (e : TensorPosition Γ ≃ TensorPosition Δ) (sorts : ∀ i, i.1 = (e i).1)
    (i : TensorPosition (Γ.map f)) : i.1 = (renamePositionEquiv f e i).1 := by
  let j := (TensorPosition.mapEquiv f Γ).symm i
  have hi : TensorPosition.mapEquiv f Γ j = i := (TensorPosition.mapEquiv f Γ).apply_symm_apply i
  rw [← hi, TensorPosition.mapEquiv_fst]
  simpa only [renamePositionEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] using
    (congrArg f (sorts j)).trans (TensorPosition.mapEquiv_fst f Δ (e j)).symm

/-- The two-block argument comparison written in a renamed signature. -/
def renameSumPositionEquiv (f : K → L) {Γ Δ Θ : List K}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ) :
    TensorPosition (Γ.map f) ⊕ TensorPosition (Δ.map f) ≃ TensorPosition (Θ.map f) :=
  (Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ)).symm.trans
    (e.trans (TensorPosition.mapEquiv f Θ))

/-- The renamed two-block comparison remains sort preserving. -/
theorem renameSumPositionEquiv_sorts (f : K → L) {Γ Δ Θ : List K}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1)
    (i : TensorPosition (Γ.map f) ⊕ TensorPosition (Δ.map f)) :
    Sum.elim Sigma.fst Sigma.fst i = (renameSumPositionEquiv f e i).1 := by
  let m := Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ)
  let j := m.symm i
  have hi : m j = i := m.apply_symm_apply i
  rw [← hi]
  change Sum.elim Sigma.fst Sigma.fst (m j) = (TensorPosition.mapEquiv f Θ (e (m.symm (m j)))).1
  rw [m.symm_apply_apply]
  rw [TensorPosition.mapEquiv_fst, ← sorts]
  cases j <;> exact TensorPosition.mapEquiv_fst f _ _

variable {R : Type u} [CommRing R] {S T : Signature.{u}}

/-- Rename the actual tensor-expression syntax, including structural
permutations and both argument-block comparisons. -/
def TensorExpression.rename (names : SignatureNames S T) :
    {X Y : TensorShape S.SortType} → TensorExpression R S X Y →
      TensorExpression R T (X.rename names.onSort) (Y.rename names.onSort)
  | _, _, .id X => .id (X.rename names.onSort)
  | _, _, .zero X Y => .zero (X.rename names.onSort) (Y.rename names.onSort)
  | _, _, .total f =>
      cast (congrArg (fun a : Arity T.SortType => TensorExpression R T (.arguments a.inputs) (.sort a.output))
        (names.totalArity f).symm) (.total (names.onTotal f))
  | _, _, .quantity q =>
      cast (congrArg (fun a : Arity T.SortType => TensorExpression R T (.arguments a.inputs) (.sort a.output))
        (names.quantityArity q).symm) (.quantity (names.onQuantity q))
  | _, _, .swap X Y => .swap (X.rename names.onSort) (Y.rename names.onSort)
  | _, _, .assoc X Y Z => .assoc (X.rename names.onSort) (Y.rename names.onSort) (Z.rename names.onSort)
  | _, _, .assocInv X Y Z => .assocInv (X.rename names.onSort) (Y.rename names.onSort) (Z.rename names.onSort)
  | _, _, .leftUnit X => .leftUnit (X.rename names.onSort)
  | _, _, .leftUnitInv X => .leftUnitInv (X.rename names.onSort)
  | _, _, .rightUnit X => .rightUnit (X.rename names.onSort)
  | _, _, .rightUnitInv X => .rightUnitInv (X.rename names.onSort)
  | _, _, .emptyArguments => .emptyArguments
  | _, _, .emptyArgumentsInv => .emptyArgumentsInv
  | _, _, .singleArgument s => .singleArgument (names.onSort s)
  | _, _, .singleArgumentInv s => .singleArgumentInv (names.onSort s)
  | _, _, .permuteArguments e sorts =>
      .permuteArguments (renamePositionEquiv names.onSort e) (renamePositionEquiv_sorts names.onSort e sorts)
  | _, _, .combineArguments e sorts =>
      .combineArguments (renameSumPositionEquiv names.onSort e) (renameSumPositionEquiv_sorts names.onSort e sorts)
  | _, _, .splitArguments e sorts =>
      .splitArguments (renameSumPositionEquiv names.onSort e) (renameSumPositionEquiv_sorts names.onSort e sorts)
  | _, _, .comp p q => .comp (p.rename names) (q.rename names)
  | _, _, .tensor p q => .tensor (p.rename names) (q.rename names)
  | _, _, .add p q => .add (p.rename names) (q.rename names)
  | _, _, .smul r p => .smul r (p.rename names)

/-- The written Law renamed along its primitive signature map. -/
def TensorLaw.rename (names : SignatureNames S T) (law : TensorLaw R S) : TensorLaw R T :=
  ⟨law.source.rename names.onSort, law.target.rename names.onSort,
    law.left.rename names, law.right.rename names⟩

/-- The actual carrier comparison on a renamed tuple of argument positions. -/
def renamedArgumentsEquiv (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) :
    (⨂[R] i : TensorPosition Γ, A.carrier (f i.1)) ≃ₗ[R]
      ⨂[R] i : TensorPosition (Γ.map f), A.carrier i.1 :=
  (PiTensorProduct.reindex R (fun i : TensorPosition Γ => A.carrier (f i.1))
    (TensorPosition.mapEquiv f Γ)).trans
    (PiTensorProduct.congr fun i =>
      (eqToIso (congrArg A.carrier
        ((TensorPosition.mapEquiv_fst f Γ ((TensorPosition.mapEquiv f Γ).symm i)).symm.trans
          (congrArg Sigma.fst ((TensorPosition.mapEquiv f Γ).apply_symm_apply i))))).toLinearEquiv)

/-- The module interpreting a renamed shape is canonically the module
interpreting that shape in the restricted primitive structure. -/
def TensorShape.renameEquiv (A : TensorStructure R T) (names : SignatureNames S T) :
    (X : TensorShape S.SortType) → X.module (A.restrict names) ≃ₗ[R] (X.rename names.onSort).module A
  | .unit => LinearEquiv.refl R R
  | .sort _ => LinearEquiv.refl R _
  | .arguments Γ => renamedArgumentsEquiv A names.onSort Γ
  | .tensor X Y => TensorProduct.congr (X.renameEquiv A names) (Y.renameEquiv A names)

/-- Rename a tuple by the actual equivalence of typed input positions. -/
def renameArguments (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (x : ∀ i : TensorPosition Γ, A.carrier (f i.1)) :
    ∀ i : TensorPosition (Γ.map f), A.carrier i.1 :=
  ((TensorPosition.mapEquiv f Γ).symm.piCongrLeft' (fun i => (A.carrier i.1 : Type u))).symm
    (fun i => (eqToIso (congrArg A.carrier
      (congrArg Sigma.fst (TensorPosition.mapEquiv_apply f Γ i)).symm)).hom (x i))

/-- The actual renamed tuple retains the entry at its original position,
transported along the declared sort equality. -/
theorem renameArguments_apply_mapEquiv (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (x : ∀ i : TensorPosition Γ, A.carrier (f i.1)) (i : TensorPosition Γ) :
    renameArguments A f Γ x (TensorPosition.mapEquiv f Γ i) =
      (eqToIso (congrArg A.carrier (congrArg Sigma.fst (TensorPosition.mapEquiv_apply f Γ i)).symm)).hom (x i) :=
  Equiv.piCongrLeft'_symm_apply_apply (fun j => (A.carrier j.1 : Type u))
    (TensorPosition.mapEquiv f Γ).symm _ i

/-- Up to the declared carrier transport, a renamed tuple has the same
entry at each renamed position. This API supports structural comparisons. -/
theorem renameArguments_apply_mapEquiv_heq (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (x : ∀ i : TensorPosition Γ, A.carrier (f i.1)) (i : TensorPosition Γ) :
    HEq (renameArguments A f Γ x (TensorPosition.mapEquiv f Γ i)) (x i) := by
  rw [renameArguments_apply_mapEquiv]
  have transport {a b : ModuleCat.{u} R} (h : a = b) (z : a) : HEq ((eqToIso h).hom z) z := by
    subst b
    rfl
  exact transport _ _

/-- The argument comparison takes pure tensors to their actual renamed tuples. -/
theorem renamedArgumentsEquiv_tprod (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (x : ∀ i : TensorPosition Γ, A.carrier (f i.1)) :
    renamedArgumentsEquiv A f Γ (tprod R x) = tprod R (renameArguments A f Γ x) := by
  rw [renamedArgumentsEquiv, LinearEquiv.trans_apply,
    PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
  apply congrArg (tprod R)
  funext i
  obtain ⟨j, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective i
  simp only [renameArguments, Equiv.piCongrLeft', Equiv.symm_symm, Equiv.coe_fn_symm_mk]
  apply eq_of_heq
  have transport {a b : ModuleCat.{u} R} (h : a = b) (z : a) : HEq ((eqToIso h).hom z) z := by
    subst b
    rfl
  refine (transport _ _).trans ?_
  symm
  simp only [eqRec_heq_iff_heq]
  exact transport _ _

/-- The renamed tuple is exactly the one used in primitive restriction. -/
theorem renameArguments_eq_reindexed (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (a : Arity S.SortType) (x : ∀ i : TensorPosition a.inputs, A.carrier (f i.1)) :
    renameArguments A f a.inputs x = reindexedTensorArguments f A.carrier rfl x := by
  rfl

/-- Scalar extension commutes with transport across an equality of arities. -/
private theorem mapScalars_cast_arity {R' : Type u} [CommRing R'] (g : R →+* R')
    {a b : Arity T.SortType} (h : a = b)
    (e : TensorExpression R T (.arguments a.inputs) (.sort a.output)) :
    (cast (congrArg (fun a : Arity T.SortType => TensorExpression R T (.arguments a.inputs) (.sort a.output)) h)
      e).mapScalars g =
    cast (congrArg (fun a : Arity T.SortType => TensorExpression R' T (.arguments a.inputs) (.sort a.output)) h)
      (e.mapScalars g) := by
  subst b
  rfl

/-- Changing coefficients commutes with renaming every written constructor. -/
theorem TensorExpression.rename_mapScalars {R' : Type u} [CommRing R']
    (names : SignatureNames S T) (g : R →+* R')
    {X Y : TensorShape S.SortType} (e : TensorExpression R S X Y) :
    (e.mapScalars g).rename names = (e.rename names).mapScalars g := by
  induction e with
  | total f =>
    simpa only [TensorExpression.mapScalars, TensorExpression.rename] using
      (mapScalars_cast_arity g (names.totalArity f).symm (.total (names.onTotal f))).symm
  | quantity q =>
    simpa only [TensorExpression.mapScalars, TensorExpression.rename] using
      (mapScalars_cast_arity g (names.quantityArity q).symm (.quantity (names.onQuantity q))).symm
  | _ => simp_all only [TensorExpression.rename, TensorExpression.mapScalars]

/-- The same coefficient change is made to both renamed sides of a Law. -/
theorem TensorLaw.rename_mapScalars {R' : Type u} [CommRing R']
    (names : SignatureNames S T) (g : R →+* R') (law : TensorLaw R S) :
    (law.mapScalars g).rename names = (law.rename names).mapScalars g := by
  cases law
  simp only [TensorLaw.mapScalars, TensorLaw.rename, TensorExpression.rename_mapScalars]

/-- Primitive evaluation commutes with transport of its declared arity. -/
private theorem eval_cast_primitive (A : TensorStructure R T) (f : S.SortType → T.SortType)
    {a : Arity S.SortType} {b : Arity T.SortType}
    (h : ⟨a.inputs.map f, f a.output⟩ = b)
    (e : TensorExpression R T (.arguments b.inputs) (.sort b.output))
    (op : TensorOperation R A.carrier b)
    (he : ∀ y, e.eval A (tprod R y) = op y)
    (x : ∀ i : TensorPosition a.inputs, A.carrier (f i.1)) :
    (cast (congrArg (fun a : Arity T.SortType => TensorExpression R T (.arguments a.inputs) (.sort a.output))
      h.symm) e).eval A (tprod R (reindexedTensorArguments f A.carrier rfl x)) =
    cast (congrArg (fun b : Arity T.SortType => (A.carrier b.output : Type u)) h.symm)
      (op (reindexedTensorArguments f A.carrier h x)) := by
  subst b
  exact he _

/-- Renaming a total primitive evaluates its actual restricted operation.
This is the primitive API for the full expression restriction theorem. -/
theorem TensorExpression.eval_rename_total_tprod (A : TensorStructure R T)
    (names : SignatureNames S T) (op : S.Total)
    (x : ∀ i : TensorPosition (S.totalArity op).inputs, A.carrier (names.onSort i.1)) :
    ((TensorExpression.total (R := R) op).rename names).eval A
      (renamedArgumentsEquiv A names.onSort (S.totalArity op).inputs (tprod R x)) =
    (A.restrict names).total op x := by
  rw [renamedArgumentsEquiv_tprod, renameArguments_eq_reindexed A names.onSort (S.totalArity op),
    TensorStructure.restrict_total_apply]
  exact eval_cast_primitive A names.onSort (names.totalArity op) (.total (names.onTotal op))
    (A.total (names.onTotal op)) (fun _ => PiTensorProduct.lift.tprod _) x

/-- Renaming a quantity primitive evaluates its actual restricted operation.
This is the quantity API for the full expression restriction theorem. -/
theorem TensorExpression.eval_rename_quantity_tprod (A : TensorStructure R T)
    (names : SignatureNames S T) (q : S.Quantity)
    (x : ∀ i : TensorPosition (S.quantityArity q).inputs, A.carrier (names.onSort i.1)) :
    ((TensorExpression.quantity (R := R) q).rename names).eval A
      (renamedArgumentsEquiv A names.onSort (S.quantityArity q).inputs (tprod R x)) =
    (A.restrict names).quantity q x := by
  rw [renamedArgumentsEquiv_tprod, renameArguments_eq_reindexed A names.onSort (S.quantityArity q),
    TensorStructure.restrict_quantity_apply]
  exact eval_cast_primitive A names.onSort (names.quantityArity q) (.quantity (names.onQuantity q))
    (A.quantity (names.onQuantity q)) (fun _ => PiTensorProduct.lift.tprod _) x

end SHIGURE
