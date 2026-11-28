import Formal.SHIGURE.Part2.Families.SignatureRename
import Formal.SHIGURE.Part2.Families.PolynomialSignatureRename

/-! # Interpretation of signature renaming

The syntactic Chapter 3 renaming interprets the same tensor Laws in the
restricted structure. The comparisons retain the actual ordered argument
positions and transport only their declared sorts.
-/

namespace SHIGURE

open CategoryTheory TensorProduct PiTensorProduct TensorRealization
open scoped TensorProduct

noncomputable section

universe u

variable {R : Type u} [CommRing R] {S T : Signature.{u}}

/-- Transport along a type equality preserves heterogeneous equality. -/
private theorem cast_heq {α β : Type u} (h : α = β) (x : α) : HEq (cast h x) x := by
  subst β
  rfl

/-- A renamed argument reads the same value at its original variable
position, including repeated occurrences of one sort. -/
theorem renameArguments_mapSorts (A : TensorStructure R T) (f : S.SortType → T.SortType)
    {Γ : List S.SortType} {s : S.SortType} (i : Var Γ s)
    (x : ∀ i : TensorPosition Γ, A.carrier (f i.1)) :
    renameArguments A f Γ x ⟨f s, i.mapSorts f⟩ = x ⟨s, i⟩ := by
  change reindexedTensorArguments f A.carrier (a := ⟨Γ, s⟩) rfl x _ = _
  rw [RealizationFamilies.reindexedTensorArguments_eq_reindex]
  exact Var.reindex_mapSorts (C := fun t => (A.carrier t : Type u)) f (fun j => x ⟨_, j⟩) i

/-- The renamed tuple preserves the value at a mapped position. -/
private theorem renameArguments_heq_map (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (x : ∀ i : TensorPosition Γ, A.carrier (f i.1))
    (i : TensorPosition Γ) :
    HEq (renameArguments A f Γ x (TensorPosition.mapEquiv f Γ i)) (x i) := by
  rw [TensorPosition.mapEquiv_apply]
  exact heq_of_eq (renameArguments_mapSorts A f i.2 x)

/-- Renaming a position equivalence commutes with its inverse. -/
private theorem renamePositionEquiv_symm_map (f : S.SortType → T.SortType)
    {Γ Δ : List S.SortType} (e : TensorPosition Γ ≃ TensorPosition Δ)
    (i : TensorPosition Δ) :
    (renamePositionEquiv f e).symm (TensorPosition.mapEquiv f Δ i) =
      TensorPosition.mapEquiv f Γ (e.symm i) := by
  change TensorPosition.mapEquiv f Γ
    (e.symm ((TensorPosition.mapEquiv f Δ).symm (TensorPosition.mapEquiv f Δ i))) = _
  rw [Equiv.symm_apply_apply]

/-- Renaming a sum-position equivalence commutes with its inverse. -/
private theorem renameSumPositionEquiv_symm_map (f : S.SortType → T.SortType)
    {Γ Δ Θ : List S.SortType}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (i : TensorPosition Θ) :
    (renameSumPositionEquiv f e).symm (TensorPosition.mapEquiv f Θ i) =
      Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ) (e.symm i) := by
  change Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ)
    (e.symm ((TensorPosition.mapEquiv f Θ).symm (TensorPosition.mapEquiv f Θ i))) = _
  rw [Equiv.symm_apply_apply]

/-- The renamed two-input tuple has the original component values. -/
private theorem renameSumArguments_heq (A : TensorStructure R T) (f : S.SortType → T.SortType)
    {Γ Δ : List S.SortType}
    (x : ∀ i : TensorPosition Γ, A.carrier (f i.1))
    (y : ∀ i : TensorPosition Δ, A.carrier (f i.1))
    (i : TensorPosition Γ ⊕ TensorPosition Δ) :
    HEq (Sum.rec (motive := fun i => A.carrier (Sum.elim Sigma.fst Sigma.fst i))
      (renameArguments A f Γ x) (renameArguments A f Δ y)
      (Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ) i))
      (Sum.rec (motive := fun i => A.carrier (f (Sum.elim Sigma.fst Sigma.fst i))) x y i) := by
  cases i with
  | inl i => exact renameArguments_heq_map A f Γ x i
  | inr i => exact renameArguments_heq_map A f Δ y i

/-- Primitive renaming preserves the interpretation of argument permutations. -/
private theorem rename_permute (A : TensorStructure R T) (names : SignatureNames S T)
    {Γ Δ : List S.SortType} (e : TensorPosition Γ ≃ TensorPosition Δ)
    (sorts : ∀ i, i.1 = (e i).1) :
    ((TensorShape.arguments Δ).renameEquiv A names).toLinearMap.comp
        ((TensorExpression.permuteArguments e sorts).eval (A.restrict names)) =
      (((TensorExpression.permuteArguments e sorts).rename names).eval A).comp
        ((TensorShape.arguments Γ).renameEquiv A names).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change renamedArgumentsEquiv A names.onSort Δ
      ((TensorExpression.permuteArguments e sorts).eval (A.restrict names) (tprod R x)) =
    (TensorExpression.permuteArguments (renamePositionEquiv names.onSort e)
      (renamePositionEquiv_sorts names.onSort e sorts)).eval A
      (renamedArgumentsEquiv A names.onSort Γ (tprod R x))
  simp only [TensorExpression.eval_permuteArguments_tprod, renamedArgumentsEquiv_tprod]
  erw [renamedArgumentsEquiv_tprod A names.onSort Δ]
  apply congrArg (tprod R)
  funext i
  obtain ⟨j, rfl⟩ := (TensorPosition.mapEquiv names.onSort Δ).surjective i
  apply eq_of_heq
  exact ((renameArguments_heq_map A names.onSort Δ _ j).trans (cast_heq _ _)).trans
    ((cast_heq _ _).trans (by
      rw [renamePositionEquiv_symm_map]
      exact renameArguments_heq_map A names.onSort Γ x (e.symm j))).symm

/-- Primitive renaming preserves the interpretation of combined arguments. -/
private theorem rename_combine (A : TensorStructure R T) (names : SignatureNames S T)
    {Γ Δ Θ : List S.SortType}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1) :
    ((TensorShape.arguments Θ).renameEquiv A names).toLinearMap.comp
        (combineArgumentsEquiv (A.restrict names) e sorts).toLinearMap =
      (combineArgumentsEquiv A (renameSumPositionEquiv names.onSort e)
        (renameSumPositionEquiv_sorts names.onSort e sorts)).toLinearMap.comp
        ((TensorShape.tensor (.arguments Γ) (.arguments Δ)).renameEquiv A names).toLinearMap := by
  let leftMap := ((TensorShape.arguments Θ).renameEquiv A names).toLinearMap.comp
    (combineArgumentsEquiv (A.restrict names) e sorts).toLinearMap
  let rightMap := (combineArgumentsEquiv A (renameSumPositionEquiv names.onSort e)
    (renameSumPositionEquiv_sorts names.onSort e sorts)).toLinearMap.comp
    ((TensorShape.tensor (.arguments Γ) (.arguments Δ)).renameEquiv A names).toLinearMap
  change leftMap = rightMap
  have generators (x : ∀ i : TensorPosition Γ, A.carrier (names.onSort i.1))
      (y : ∀ i : TensorPosition Δ, A.carrier (names.onSort i.1)) :
      leftMap (tprod R x ⊗ₜ[R] tprod R y) = rightMap (tprod R x ⊗ₜ[R] tprod R y) := by
    change renamedArgumentsEquiv A names.onSort Θ
        (combineArgumentsEquiv (A.restrict names) e sorts (tprod R x ⊗ₜ[R] tprod R y)) =
      combineArgumentsEquiv A (renameSumPositionEquiv names.onSort e)
        (renameSumPositionEquiv_sorts names.onSort e sorts)
        (renamedArgumentsEquiv A names.onSort Γ (tprod R x) ⊗ₜ[R]
          renamedArgumentsEquiv A names.onSort Δ (tprod R y))
    simp only [combineArgumentsEquiv_tprod, renamedArgumentsEquiv_tprod]
    erw [renamedArgumentsEquiv_tprod A names.onSort Θ]
    apply congrArg (tprod R)
    funext i
    obtain ⟨j, rfl⟩ := (TensorPosition.mapEquiv names.onSort Θ).surjective i
    apply eq_of_heq
    exact ((renameArguments_heq_map A names.onSort Θ _ j).trans (cast_heq _ _)).trans
      ((cast_heq _ _).trans (by
        rw [renameSumPositionEquiv_symm_map]
        exact renameSumArguments_heq A names.onSort x y (e.symm j))).symm
  apply TensorProduct.ext'
  intro x y
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => rw [add_tmul, map_add, map_add, hx, hx']
  | smul_tprod a x =>
    rw [← smul_tmul', map_smul, map_smul]
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' =>
      simp only [tmul_add, map_add, smul_add]
      exact congrArg₂ (· + ·) hy hy'
    | smul_tprod b y => rw [tmul_smul, map_smul, map_smul, generators]; rfl

/-- An invertible natural square gives the corresponding inverse square. -/
private theorem natural_inverse {P Q P' Q' : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']
    (e : P ≃ₗ[R] Q) (e' : P' ≃ₗ[R] Q')
    (f : P →ₗ[R] P') (g : Q →ₗ[R] Q')
    (square : g.comp e.toLinearMap = e'.toLinearMap.comp f) :
    f.comp e.symm.toLinearMap = e'.symm.toLinearMap.comp g := by
  ext x
  change f (e.symm x) = e'.symm (g x)
  apply e'.injective
  have atInput := LinearMap.congr_fun square (e.symm x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using atInput.symm

/-- Primitive renaming preserves the interpretation of the empty input. -/
private theorem rename_empty (A : TensorStructure R T) (names : SignatureNames S T) :
    (inputTensorUnit R (A.restrict names).carrier).toLinearMap =
      (inputTensorUnit R A.carrier).toLinearMap.comp
        ((TensorShape.arguments []).renameEquiv A names).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change inputTensorUnit R (A.restrict names).carrier (tprod R x) =
    inputTensorUnit R A.carrier (renamedArgumentsEquiv A names.onSort [] (tprod R x))
  simp only [renamedArgumentsEquiv_tprod, inputTensorUnit_tprod]
  exact (inputTensorUnit_tprod R A.carrier (renameArguments A names.onSort [] x)).symm

/-- Primitive renaming preserves the interpretation of a single argument. -/
private theorem rename_single (A : TensorStructure R T) (names : SignatureNames S T)
    (s : S.SortType) :
    (singleArgumentEquiv (A.restrict names).carrier s).toLinearMap =
      (singleArgumentEquiv A.carrier (names.onSort s)).toLinearMap.comp
        ((TensorShape.arguments [s]).renameEquiv A names).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change singleArgumentEquiv (A.restrict names).carrier s (tprod R x) =
    singleArgumentEquiv A.carrier (names.onSort s)
      (renamedArgumentsEquiv A names.onSort [s] (tprod R x))
  simp only [renamedArgumentsEquiv_tprod, singleArgumentEquiv_tprod]
  erw [singleArgumentEquiv_tprod A.carrier (names.onSort s)]
  exact (renameArguments_mapSorts A names.onSort (Var.here (Γ := [])) x).symm

/-- Every written tensor constructor interprets the same linear map
under Chapter 3 signature restriction. This is the expression comparison
used to prove preservation and reflection of written tensor Laws. -/
theorem TensorExpression.eval_rename (A : TensorStructure R T) (names : SignatureNames S T)
    {X Y : TensorShape S.SortType} (term : TensorExpression R S X Y) :
    (Y.renameEquiv A names).toLinearMap.comp (term.eval (A.restrict names)) =
      ((term.rename names).eval A).comp (X.renameEquiv A names).toLinearMap := by
  induction term with
  | id X => rw [TensorExpression.eval, TensorExpression.rename, TensorExpression.eval,
      LinearMap.comp_id, LinearMap.id_comp]
  | zero X Y => simp only [TensorExpression.eval, TensorExpression.rename,
      LinearMap.comp_zero, LinearMap.zero_comp]
  | total op =>
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.lift ((A.restrict names).total op) (tprod R x) = _
    rw [PiTensorProduct.lift.tprod]
    exact (TensorExpression.eval_rename_total_tprod A names op x).symm
  | quantity q =>
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.lift ((A.restrict names).quantity q) (tprod R x) = _
    rw [PiTensorProduct.lift.tprod]
    exact (TensorExpression.eval_rename_quantity_tprod A names q x).symm
  | swap X Y => apply TensorProduct.ext'; intro x y; rfl
  | assoc X Y Z => apply TensorProduct.ext_threefold; intro x y z; rfl
  | assocInv X Y Z => apply TensorProduct.ext_threefold'; intro x y z; rfl
  | leftUnit X =>
    apply TensorProduct.ext'
    intro r x
    change X.renameEquiv A names ((r : R) • x) = r • X.renameEquiv A names x
    exact map_smul _ _ _
  | rightUnit X =>
    apply TensorProduct.ext'
    intro x r
    change X.renameEquiv A names ((r : R) • x) = r • X.renameEquiv A names x
    exact map_smul _ _ _
  | leftUnitInv X => apply LinearMap.ext; intro x; rfl
  | rightUnitInv X => apply LinearMap.ext; intro x; rfl
  | emptyArgumentsInv => exact rename_empty A names
  | emptyArguments =>
    exact natural_inverse (inputTensorUnit R (A.restrict names).carrier)
      (inputTensorUnit R A.carrier) _ _ (rename_empty A names)
  | singleArgumentInv s => exact rename_single A names s
  | singleArgument s =>
    exact natural_inverse (singleArgumentEquiv (A.restrict names).carrier s)
      (singleArgumentEquiv A.carrier (names.onSort s)) _ _ (rename_single A names s)
  | permuteArguments e sorts => exact rename_permute A names e sorts
  | combineArguments e sorts => exact rename_combine A names e sorts
  | splitArguments e sorts =>
    exact natural_inverse (combineArgumentsEquiv (A.restrict names) e sorts)
      (combineArgumentsEquiv A (renameSumPositionEquiv names.onSort e)
        (renameSumPositionEquiv_sorts names.onSort e sorts)) _ _ (rename_combine A names e sorts)
  | comp p q hp hq =>
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun hq (p.eval (A.restrict names) x)).trans
      (congrArg ((q.rename names).eval A) (LinearMap.congr_fun hp x))
  | tensor p q hp hq =>
    apply TensorProduct.ext'
    intro x y
    simp only [TensorExpression.eval, TensorExpression.rename, TensorShape.renameEquiv,
      LinearMap.comp_apply]
    exact congrArg₂ (TensorProduct.tmul R) (LinearMap.congr_fun hp x) (LinearMap.congr_fun hq y)
  | add p q hp hq =>
    simp only [TensorExpression.eval, TensorExpression.rename,
      LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | smul r p hp =>
    rw [TensorExpression.eval, TensorExpression.rename, TensorExpression.eval,
      LinearMap.comp_smul, LinearMap.smul_comp, hp]

/-- A genuinely renamed written tensor Law holds exactly when its original
Law holds after restriction of primitive data. -/
theorem TensorLaw.holds_rename_iff (names : SignatureNames S T) (law : TensorLaw R S)
    (A : TensorStructure R T) :
    (law.rename names).holds A ↔ law.holds (A.restrict names) := by
  change (law.left.rename names).eval A = (law.right.rename names).eval A ↔
    law.left.eval (A.restrict names) = law.right.eval (A.restrict names)
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply (law.target.renameEquiv A names).injective
    exact (LinearMap.congr_fun (law.left.eval_rename A names) x).trans
      ((LinearMap.congr_fun h (law.source.renameEquiv A names x)).trans
        (LinearMap.congr_fun (law.right.eval_rename A names) x).symm)
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (law.source.renameEquiv A names).surjective x
    exact (LinearMap.congr_fun (law.left.eval_rename A names) y).symm.trans
      ((congrArg (law.target.renameEquiv A names) (LinearMap.congr_fun h y)).trans
        (LinearMap.congr_fun (law.right.eval_rename A names) y))

end

end SHIGURE
