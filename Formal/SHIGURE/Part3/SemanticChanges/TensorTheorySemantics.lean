import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly
import Formal.SHIGURE.Part3.SemanticChanges.TensorStructuralWiring
import Formal.SHIGURE.Part2.Families.SignatureRenameEvaluation
import Formal.SHIGURE.Part2.Families.AffineRealizations
import Formal.SHIGURE.Part2.Tensor.DomainBaseChange
import Formal.SHIGURE.Part2.Tensor.ExpressionBaseChange
import Formal.SHIGURE.Part2.Tensor.CoefficientPoints
import Formal.SHIGURE.Part2.Descent.ExpressionNaturality
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # Typed tensor interpretations and coherent model pullbacks

## Implementation notes

The original statements are retained in a separate leaf. Model-pullback
extensionality is proved over an abstract category of structures before using
model Law witnesses, avoiding a large kernel reduction. Public native rows
and their proved unit/composition laws can be reindexed by context functors.
-/

open CategoryTheory Opposite
open scoped TensorProduct
universe u v w
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace TensorTheory
open TensorRealization

variable {k R : Type u} [CommRing k] [CommRing R] {S T W : Signature.{u}}

/-- Typed replacement programs over the base ring for total and quantity declarations. -/
structure Substitution (k : Type u) (S T : Signature.{u}) where
  onSort : S.SortType → T.SortType
  total (f : S.Total) : TensorExpression k T (.arguments ((S.totalArity f).inputs.map onSort))
    (.sort (onSort (S.totalArity f).output))
  quantity (q : S.Quantity) : TensorExpression k T (.arguments ((S.quantityArity q).inputs.map onSort))
    (.sort (onSort (S.quantityArity q).output))

/-- Setting 7.1 tensor substitution. Extend scalars in each total and quantity expression while
keeping the sort map used to type the pullback. -/
def Substitution.mapScalars (i : Substitution k S T) (b : k →+* R) : Substitution R S T where
  onSort := i.onSort
  total f := (i.total f).mapScalars b
  quantity q := (i.quantity q).mapScalars b

/-- Translate all expression constructors, including permutations and the two block comparisons. -/
def Substitution.expression (i : Substitution R S T) :
    {X Y : TensorShape S.SortType} → TensorExpression R S X Y →
      TensorExpression R T (X.rename i.onSort) (Y.rename i.onSort)
  | _, _, .id X => .id (X.rename i.onSort)
  | _, _, .zero X Y => .zero (X.rename i.onSort) (Y.rename i.onSort)
  | _, _, .total f => i.total f
  | _, _, .quantity q => i.quantity q
  | _, _, .swap X Y => .swap (X.rename i.onSort) (Y.rename i.onSort)
  | _, _, .assoc X Y Z => .assoc (X.rename i.onSort) (Y.rename i.onSort) (Z.rename i.onSort)
  | _, _, .assocInv X Y Z => .assocInv (X.rename i.onSort) (Y.rename i.onSort) (Z.rename i.onSort)
  | _, _, .leftUnit X => .leftUnit (X.rename i.onSort)
  | _, _, .leftUnitInv X => .leftUnitInv (X.rename i.onSort)
  | _, _, .rightUnit X => .rightUnit (X.rename i.onSort)
  | _, _, .rightUnitInv X => .rightUnitInv (X.rename i.onSort)
  | _, _, .emptyArguments => .emptyArguments
  | _, _, .emptyArgumentsInv => .emptyArgumentsInv
  | _, _, .singleArgument s => .singleArgument (i.onSort s)
  | _, _, .singleArgumentInv s => .singleArgumentInv (i.onSort s)
  | _, _, .permuteArguments e sorts =>
      .permuteArguments (renamePositionEquiv i.onSort e) (renamePositionEquiv_sorts i.onSort e sorts)
  | _, _, .combineArguments e sorts =>
      .combineArguments (renameSumPositionEquiv i.onSort e) (renameSumPositionEquiv_sorts i.onSort e sorts)
  | _, _, .splitArguments e sorts =>
      .splitArguments (renameSumPositionEquiv i.onSort e) (renameSumPositionEquiv_sorts i.onSort e sorts)
  | _, _, .comp p q => .comp (i.expression p) (i.expression q)
  | _, _, .tensor p q => .tensor (i.expression p) (i.expression q)
  | _, _, .add p q => .add (i.expression p) (i.expression q)
  | _, _, .smul r p => .smul r (i.expression p)

/-- The name-only case includes the declaration restriction maps of Part II. -/
def Substitution.ofNames (names : SignatureNames S T) : Substitution k S T where
  onSort := names.onSort
  total f := (TensorExpression.total f : TensorExpression k S _ _).rename names
  quantity q := (TensorExpression.quantity q : TensorExpression k S _ _).rename names

omit [CommRing k] in
/-- Substitution by signature names agrees with primitive renaming on every tensor expression. -/
theorem Substitution.ofNames_expression (names : SignatureNames S T) {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) : (Substitution.ofNames names).expression e = e.rename names := by
  induction e <;> first | rfl | simp only [Substitution.expression, TensorExpression.rename, *]

/-- Compose programs by typed substitution, transporting the two successive list maps. -/
def Substitution.comp (j : Substitution k T W) (i : Substitution k S T) : Substitution k S W where
  onSort := j.onSort ∘ i.onSort
  total f := by simpa only [TensorShape.rename, List.map_map] using j.expression (i.total f)
  quantity q := by simpa only [TensorShape.rename, List.map_map] using j.expression (i.quantity q)

/-- Shape renaming by the identity preserves every declared argument position. -/
private theorem tensorShape_rename_id (X : TensorShape S.SortType) : X.rename id = X := by
  induction X with
  | unit => rfl
  | sort s => rfl
  | arguments Γ => exact congrArg TensorShape.arguments (List.map_id Γ)
  | tensor X Y ihX ihY => exact congrArg₂ TensorShape.tensor ihX ihY

/-- Shape renaming composes according to the actual two list maps. -/
private theorem tensorShape_rename_comp (X : TensorShape S.SortType)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    (X.rename f).rename g = X.rename (g ∘ f) := by
  induction X with
  | unit => rfl
  | sort s => rfl
  | arguments Γ => exact congrArg TensorShape.arguments List.map_map
  | tensor X Y ihX ihY => exact congrArg₂ TensorShape.tensor ihX ihY

/-- Extensional heterogeneous equality of equivalences with explicit endpoint equalities. -/
private theorem tensorEquivHEq {α β α' β' : Type u} {e : α ≃ β} {e' : α' ≃ β'}
    (hα : α = α') (hβ : β = β')
    (h : ∀ x x', HEq x x' → HEq (e x) (e' x')) : HEq e e' := by
  cases hα
  cases hβ
  apply heq_of_eq
  apply Equiv.ext
  intro x
  exact eq_of_heq (h x x HEq.rfl)

/-- A dependent position is determined by its sort and its transported variable. -/
private theorem tensorPositionHEq {Γ Δ : List S.SortType} {s : S.SortType}
    {v : Var Γ s} {w : Var Δ s} (hΓ : Γ = Δ) (h : HEq v w) :
    HEq (⟨s,v⟩ : TensorPosition Γ) (⟨s,w⟩ : TensorPosition Δ) := by
  cases hΓ
  cases h
  rfl

/-- Identity position renaming keeps each occurrence, with its list transport explicit. -/
private theorem tensorPosition_mapEquiv_identity (Γ : List S.SortType) :
    HEq (TensorPosition.mapEquiv id Γ) (Equiv.refl (TensorPosition Γ)) := by
  apply tensorEquivHEq rfl (congrArg TensorPosition (List.map_id Γ))
  intro p p' hp
  cases hp
  rw [TensorPosition.mapEquiv_apply]
  apply tensorPositionHEq (List.map_id Γ)
  have hv := congrFun (congrFun (@Renaming.mapSorts_id_eq_castContext S.SortType Γ) p.1) p.2
  exact (heq_of_eq hv).trans (cast_heq _ _)

/-- Successive position renaming keeps the same occurrence as the composite sort map. -/
private theorem tensorPosition_mapEquiv_composition (Γ : List S.SortType)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    HEq ((TensorPosition.mapEquiv f Γ).trans (TensorPosition.mapEquiv g (Γ.map f)))
      (TensorPosition.mapEquiv (g ∘ f) Γ) := by
  apply tensorEquivHEq rfl (congrArg TensorPosition (List.map_map (l := Γ)))
  intro p p' hp
  cases hp
  simp only [Equiv.trans_apply, TensorPosition.mapEquiv_apply]
  apply tensorPositionHEq (List.map_map (l := Γ))
  have h := Renaming.castContext_mapSorts_twice f g p.2
  exact (cast_heq _ _).symm.trans (heq_of_eq h)

/-- Heterogeneous equality is preserved by the three equivalences defining a renamed routing. -/
private theorem tensorEquivRenameHEq
    {α β γ δ α' β' γ' δ' : Type u}
    {a : α ≃ β} {b : α ≃ γ} {c : γ ≃ δ}
    {a' : α' ≃ β'} {b' : α' ≃ γ'} {c' : γ' ≃ δ'}
    (hα : α = α') (hβ : β = β') (hγ : γ = γ') (hδ : δ = δ')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') :
    HEq (a.symm.trans (b.trans c)) (a'.symm.trans (b'.trans c')) := by
  cases hα
  cases hβ
  cases hγ
  cases hδ
  cases ha
  cases hb
  cases hc
  rfl

/-- Heterogeneous equality of block reindexing is componentwise. -/
private theorem tensorEquivSumHEq {α β γ δ α' β' γ' δ' : Type u}
    {a : α ≃ β} {b : γ ≃ δ} {a' : α' ≃ β'} {b' : γ' ≃ δ'}
    (hα : α = α') (hβ : β = β') (hγ : γ = γ') (hδ : δ = δ')
    (ha : HEq a a') (hb : HEq b b') : HEq (Equiv.sumCongr a b) (Equiv.sumCongr a' b') := by
  cases hα
  cases hβ
  cases hγ
  cases hδ
  cases ha
  cases hb
  rfl

/-- Cancel identity sort renaming on an ordered routing up to list transport.
Argument occurrences remain distinct, which supplies the permutation case of substitution's unit law. -/
private theorem tensorRenamePosition_identity {Γ Δ : List S.SortType}
    (e : TensorPosition Γ ≃ TensorPosition Δ) : HEq (renamePositionEquiv id e) e := by
  have h := tensorEquivRenameHEq rfl (congrArg TensorPosition (List.map_id Γ)) rfl
    (congrArg TensorPosition (List.map_id Δ))
    (tensorPosition_mapEquiv_identity Γ) (HEq.rfl : HEq e e) (tensorPosition_mapEquiv_identity Δ)
  simpa only [Equiv.refl_symm, Equiv.refl_trans, Equiv.trans_refl] using h

/-- Cancel identity sort renaming on a two-block routing, including the transports
of both input lists. This handles argument combination and splitting in the substitution unit law. -/
private theorem tensorRenameSumPosition_identity {Γ Δ Θ : List S.SortType}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ) :
    HEq (renameSumPositionEquiv id e) e := by
  have hb := tensorEquivSumHEq rfl (congrArg TensorPosition (List.map_id Γ)) rfl
    (congrArg TensorPosition (List.map_id Δ))
    (tensorPosition_mapEquiv_identity Γ) (tensorPosition_mapEquiv_identity Δ)
  have h := tensorEquivRenameHEq rfl
    (congrArg₂ Sum (congrArg TensorPosition (List.map_id Γ))
      (congrArg TensorPosition (List.map_id Δ))) rfl
    (congrArg TensorPosition (List.map_id Θ)) hb (HEq.rfl : HEq e e)
    (tensorPosition_mapEquiv_identity Θ)
  simpa only [Equiv.sumCongr_refl, Equiv.refl_symm, Equiv.refl_trans,
    Equiv.trans_refl] using h

/-- Align successive sort renamings of an ordered routing with their composite.
The comparison follows positions rather than requiring injectivity of either sort map. -/
private theorem tensorRenamePosition_composition {Γ Δ : List S.SortType}
    (e : TensorPosition Γ ≃ TensorPosition Δ)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    HEq (renamePositionEquiv g (renamePositionEquiv f e))
      (renamePositionEquiv (g ∘ f) e) := by
  have fold : renamePositionEquiv g (renamePositionEquiv f e) =
      ((TensorPosition.mapEquiv f Γ).trans (TensorPosition.mapEquiv g (Γ.map f))).symm.trans
        (e.trans ((TensorPosition.mapEquiv f Δ).trans (TensorPosition.mapEquiv g (Δ.map f)))) := by
    apply Equiv.ext
    intro p
    rfl
  apply (heq_of_eq fold).trans
  exact tensorEquivRenameHEq rfl (congrArg TensorPosition (List.map_map (l := Γ))) rfl
    (congrArg TensorPosition (List.map_map (l := Δ)))
    (tensorPosition_mapEquiv_composition Γ f g) HEq.rfl
    (tensorPosition_mapEquiv_composition Δ f g)

/-- Align successive renamings of a two-block routing with the composite sort map.
Both input blocks are transported separately for the combine and split cases of substitution composition. -/
private theorem tensorRenameSumPosition_composition {Γ Δ Θ : List S.SortType}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    HEq (renameSumPositionEquiv g (renameSumPositionEquiv f e))
      (renameSumPositionEquiv (g ∘ f) e) := by
  let a := Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ)
  let b := Equiv.sumCongr (TensorPosition.mapEquiv g (Γ.map f)) (TensorPosition.mapEquiv g (Δ.map f))
  have fold : renameSumPositionEquiv g (renameSumPositionEquiv f e) =
      (a.trans b).symm.trans
        (e.trans ((TensorPosition.mapEquiv f Θ).trans (TensorPosition.mapEquiv g (Θ.map f)))) := by
    apply Equiv.ext
    intro p
    rfl
  have hb : HEq (a.trans b)
      (Equiv.sumCongr (TensorPosition.mapEquiv (g ∘ f) Γ) (TensorPosition.mapEquiv (g ∘ f) Δ)) := by
    dsimp only [a, b]
    rw [Equiv.sumCongr_trans]
    exact tensorEquivSumHEq rfl (congrArg TensorPosition (List.map_map (l := Γ))) rfl
      (congrArg TensorPosition (List.map_map (l := Δ)))
      (tensorPosition_mapEquiv_composition Γ f g) (tensorPosition_mapEquiv_composition Δ f g)
  apply (heq_of_eq fold).trans
  exact tensorEquivRenameHEq rfl
    (congrArg₂ Sum (congrArg TensorPosition (List.map_map (l := Γ)))
      (congrArg TensorPosition (List.map_map (l := Δ)))) rfl
    (congrArg TensorPosition (List.map_map (l := Θ))) hb HEq.rfl
    (tensorPosition_mapEquiv_composition Θ f g)

omit [CommRing k] in
/-- Unary shape-dependent constructors preserve equality of their shape argument. -/
private theorem tensorExpressionUnaryHEq
    {a b : TensorShape S.SortType → TensorShape S.SortType}
    {F : (X : TensorShape S.SortType) → TensorExpression k S (a X) (b X)}
    {X X' : TensorShape S.SortType} (h : X = X') : HEq (F X) (F X') := by
  cases h
  rfl

omit [CommRing k] in
/-- Two-shape structural constructors preserve equality of both shape arguments. -/
private theorem tensorExpressionBinaryHEq
    {a b : TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType}
    {F : (X Y : TensorShape S.SortType) → TensorExpression k S (a X Y) (b X Y)}
    {X Y X' Y' : TensorShape S.SortType} (hX : X = X') (hY : Y = Y') :
    HEq (F X Y) (F X' Y') := by
  cases hX
  cases hY
  rfl

omit [CommRing k] in
/-- Transport a three-shape structural constructor through equal shape arguments.
This handles associators when proving the unit and composition laws for typed substitution. -/
private theorem tensorExpressionTernaryHEq
    {a b : TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType}
    {F : (X Y Z : TensorShape S.SortType) → TensorExpression k S (a X Y Z) (b X Y Z)}
    {X Y Z X' Y' Z' : TensorShape S.SortType}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') : HEq (F X Y Z) (F X' Y' Z') := by
  cases hX
  cases hY
  cases hZ
  rfl

omit [CommRing k] in
/-- Lift compatible shape and expression transports through sequential composition.
The shared intermediate-shape equality makes this applicable to the dependent substitution inductions. -/
private theorem tensorExpressionCompHEq {X Y Z X' Y' Z' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {b : TensorExpression k S Y Z}
    {a' : TensorExpression k S X' Y'} {b' : TensorExpression k S Y' Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (ha : HEq a a') (hb : HEq b b') :
    HEq (a.comp b) (a'.comp b') := by
  cases hX; cases hY; cases hZ; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Lift transports of two expressions and all four boundaries through tensoring.
This supplies the parallel-composition case of the typed substitution coherence proofs. -/
private theorem tensorExpressionTensorHEq {X Y Z V X' Y' Z' V' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {b : TensorExpression k S Z V}
    {a' : TensorExpression k S X' Y'} {b' : TensorExpression k S Z' V'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hV : V = V')
    (ha : HEq a a') (hb : HEq b b') : HEq (a.tensor b) (a'.tensor b') := by
  cases hX; cases hY; cases hZ; cases hV; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Lift compatible boundary and summand transports through expression addition.
This preserves the additive cases of substitution's unit and composition inductions. -/
private theorem tensorExpressionAddHEq {X Y X' Y' : TensorShape S.SortType}
    {a b : TensorExpression k S X Y} {a' b' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') (hb : HEq b b') :
    HEq (a.add b) (a'.add b') := by
  cases hX; cases hY; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Lift an expression transport through scalar multiplication with the scalar fixed.
This supplies the scalar case of substitution coherence without imposing algebraic assumptions. -/
private theorem tensorExpressionSmulHEq {X Y X' Y' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {a' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') (c : k) :
    HEq (TensorExpression.smul c a) (TensorExpression.smul c a') := by
  cases hX; cases hY; cases ha; rfl

omit [CommRing k] in
/-- Transport a permutation expression along equal ordered lists and a matching routing.
The sort-preservation witnesses are propositions, so no extra equality of those witnesses is required. -/
private theorem tensorExpressionPermuteHEq {Γ Δ Γ' Δ' : List S.SortType}
    {e : TensorPosition Γ ≃ TensorPosition Δ} {e' : TensorPosition Γ' ≃ TensorPosition Δ'}
    {p : ∀ i, i.1 = (e i).1} {p' : ∀ i, i.1 = (e' i).1}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (h : HEq e e') :
    HEq (TensorExpression.permuteArguments (R := k) (sig := S) e p)
      (TensorExpression.permuteArguments (R := k) (sig := S) e' p') := by
  cases hΓ; cases hΔ; cases h; rfl

omit [CommRing k] in
/-- Transport argument combination along equal input blocks, output lists, and routings.
This isolates dependent casts from the ordered-arity substitution coherence proofs. -/
private theorem tensorExpressionCombineHEq {Γ Δ Θ Γ' Δ' Θ' : List S.SortType}
    {e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ}
    {e' : TensorPosition Γ' ⊕ TensorPosition Δ' ≃ TensorPosition Θ'}
    {p : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1}
    {p' : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e' i).1}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hΘ : Θ = Θ') (h : HEq e e') :
    HEq (TensorExpression.combineArguments (R := k) (sig := S) e p)
      (TensorExpression.combineArguments (R := k) (sig := S) e' p') := by
  cases hΓ; cases hΔ; cases hΘ; cases h; rfl

omit [CommRing k] in
/-- Transport argument splitting along equal block lists and a matching routing.
This provides the inverse-routing case of the ordered-arity substitution coherence proofs. -/
private theorem tensorExpressionSplitHEq {Γ Δ Θ Γ' Δ' Θ' : List S.SortType}
    {e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ}
    {e' : TensorPosition Γ' ⊕ TensorPosition Δ' ≃ TensorPosition Θ'}
    {p : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1}
    {p' : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e' i).1}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hΘ : Θ = Θ') (h : HEq e e') :
    HEq (TensorExpression.splitArguments (R := k) (sig := S) e p)
      (TensorExpression.splitArguments (R := k) (sig := S) e' p') := by
  cases hΓ; cases hΔ; cases hΘ; cases h; rfl

omit [CommRing k] in
/-- The identity substitution fixes each tensor expression up to transport of its shapes. -/
theorem substitution_expression_identity {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) :
    HEq ((Substitution.ofNames (SignatureNames.identity S) : Substitution k S S).expression e) e := by
  induction e with
  | id X => exact tensorExpressionUnaryHEq (F := @TensorExpression.id k S) (tensorShape_rename_id X)
  | zero X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.zero k S) (tensorShape_rename_id X) (tensorShape_rename_id Y)
  | total f =>
      simp only [Substitution.expression, Substitution.ofNames, TensorExpression.rename,
      SignatureNames.identity, cast_heq_iff_heq]
      rfl
  | quantity q =>
      simp only [Substitution.expression, Substitution.ofNames, TensorExpression.rename,
      SignatureNames.identity, cast_heq_iff_heq]
      rfl
  | swap X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.swap k S) (tensorShape_rename_id X) (tensorShape_rename_id Y)
  | assoc X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assoc k S) (tensorShape_rename_id X) (tensorShape_rename_id Y) (tensorShape_rename_id Z)
  | assocInv X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assocInv k S) (tensorShape_rename_id X) (tensorShape_rename_id Y) (tensorShape_rename_id Z)
  | leftUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnit k S) (tensorShape_rename_id X)
  | leftUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnitInv k S) (tensorShape_rename_id X)
  | rightUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnit k S) (tensorShape_rename_id X)
  | rightUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnitInv k S) (tensorShape_rename_id X)
  | emptyArguments => rfl
  | emptyArgumentsInv => rfl
  | singleArgument s => rfl
  | singleArgumentInv s => rfl
  | permuteArguments e p => exact tensorExpressionPermuteHEq (List.map_id _) (List.map_id _) (tensorRenamePosition_identity e)
  | combineArguments e p => exact tensorExpressionCombineHEq (List.map_id _) (List.map_id _) (List.map_id _) (tensorRenameSumPosition_identity e)
  | splitArguments e p => exact tensorExpressionSplitHEq (List.map_id _) (List.map_id _) (List.map_id _) (tensorRenameSumPosition_identity e)
  | comp a b ha hb => exact tensorExpressionCompHEq (tensorShape_rename_id _) (tensorShape_rename_id _) (tensorShape_rename_id _) ha hb
  | tensor a b ha hb => exact tensorExpressionTensorHEq (tensorShape_rename_id _) (tensorShape_rename_id _) (tensorShape_rename_id _) (tensorShape_rename_id _) ha hb
  | add a b ha hb => exact tensorExpressionAddHEq (tensorShape_rename_id _) (tensorShape_rename_id _) ha hb
  | smul c a ha => exact tensorExpressionSmulHEq (tensorShape_rename_id _) (tensorShape_rename_id _) ha c

omit [CommRing k] in
/-- Successive substitutions agree with the composite substitution up to transport of shapes. -/
theorem substitution_expression_comp (i : Substitution k S T) (j : Substitution k T W)
    {X Y : TensorShape S.SortType} (e : TensorExpression k S X Y) :
    HEq (j.expression (i.expression e)) ((j.comp i).expression e) := by
  induction e with
  | id X => exact tensorExpressionUnaryHEq (F := @TensorExpression.id k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | zero X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.zero k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort)
  | total f => simp only [Substitution.expression, Substitution.comp, eq_mp_eq_cast, heq_cast_iff_heq]; rfl
  | quantity q => simp only [Substitution.expression, Substitution.comp, eq_mp_eq_cast, heq_cast_iff_heq]; rfl
  | swap X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.swap k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort)
  | assoc X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assoc k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort) (tensorShape_rename_comp Z i.onSort j.onSort)
  | assocInv X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assocInv k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort) (tensorShape_rename_comp Z i.onSort j.onSort)
  | leftUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnit k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | leftUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnitInv k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | rightUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnit k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | rightUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnitInv k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | emptyArguments => rfl
  | emptyArgumentsInv => rfl
  | singleArgument s => rfl
  | singleArgumentInv s => rfl
  | permuteArguments e p => exact tensorExpressionPermuteHEq List.map_map List.map_map (tensorRenamePosition_composition e i.onSort j.onSort)
  | combineArguments e p => exact tensorExpressionCombineHEq List.map_map List.map_map List.map_map (tensorRenameSumPosition_composition e i.onSort j.onSort)
  | splitArguments e p => exact tensorExpressionSplitHEq List.map_map List.map_map List.map_map (tensorRenameSumPosition_composition e i.onSort j.onSort)
  | comp a b ha hb => exact tensorExpressionCompHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha hb
  | tensor a b ha hb => exact tensorExpressionTensorHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha hb
  | add a b ha hb => exact tensorExpressionAddHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha hb
  | smul c a ha => exact tensorExpressionSmulHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha c

/-- The primitive obtained by evaluating a replacement on the reindexed pure tensor. -/
def operation (A : TensorStructure R T) (f : S.SortType → T.SortType) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    TensorOperation R (A.carrier ∘ f) a :=
  ((e.eval A).comp (renamedArgumentsEquiv (S := S) A f a.inputs).toLinearMap).compMultilinearMap
    (PiTensorProduct.tprod R)

/-- The complete typed substitution on the tensor structure, for arbitrary modules. -/
def structurePullback (i : Substitution R S T) (A : TensorStructure R T) : TensorStructure R S where
  carrier := A.carrier ∘ i.onSort
  total f := operation A i.onSort (S.totalArity f) (i.total f)
  quantity q := operation A i.onSort (S.quantityArity q) (i.quantity q)

/-- Show that evaluating a replacement program respects every structure morphism.
Naturality of expression evaluation and position reindexing makes the reduct act on noninvertible maps too. -/
private theorem operation_natural {A B : TensorStructure R T} (h : A ⟶ B)
    (f : S.SortType → T.SortType) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output)))
    (x : ∀ i : TensorPosition a.inputs, A.carrier (f i.1)) :
    h.onSort _ (operation A f a e x) =
      operation B f a e (fun i => h.onSort _ (x i)) := by
  change h.onSort _ (e.eval A (renamedArgumentsEquiv A f a.inputs (PiTensorProduct.tprod R x))) =
    e.eval B (renamedArgumentsEquiv B f a.inputs (PiTensorProduct.tprod R (fun i => h.onSort _ (x i))))
  rw [renamedArgumentsEquiv_tprod, renamedArgumentsEquiv_tprod]
  have he := LinearMap.congr_fun (e.eval_natural h) (PiTensorProduct.tprod R (renameArguments A f a.inputs x))
  change h.onSort _ _ = e.eval B (PiTensorProduct.map (fun i : TensorPosition (a.inputs.map f) => h.onSort i.1) _) at he
  rw [PiTensorProduct.map_tprod] at he
  refine he.trans (congrArg (e.eval B) (congrArg (PiTensorProduct.tprod R) ?_))
  funext i
  obtain ⟨⟨s, v⟩, rfl⟩ := (TensorPosition.mapEquiv f a.inputs).surjective i
  rw [TensorPosition.mapEquiv_apply]
  simp only [renameArguments_mapSorts]

/-- The theory reduct acts on all structure-preserving linear maps. -/
def pullback (i : Substitution R S T) : TensorStructure R T ⥤ TensorStructure R S where
  obj := structurePullback i
  map h := {
    onSort := fun s => h.onSort (i.onSort s)
    preservesTotal := fun f x => operation_natural h i.onSort _ (i.total f) x
    preservesQuantity := fun q x => operation_natural h i.onSort _ (i.quantity q) x }
  map_id _ := TensorStructure.Hom.ext rfl
  map_comp _ _ := TensorStructure.Hom.ext rfl

/-- The tensor-shape comparison exactly reindexes typed positions, also for merged sorts. -/
def shapeEquiv (i : Substitution R S T) (A : TensorStructure R T) :
    (X : TensorShape S.SortType) → X.module (structurePullback i A) ≃ₗ[R] (X.rename i.onSort).module A
  | .unit => LinearEquiv.refl R _
  | .sort _ => LinearEquiv.refl R _
  | .arguments Γ => renamedArgumentsEquiv (S := S) A i.onSort Γ
  | .tensor X Y => TensorProduct.congr (shapeEquiv i A X) (shapeEquiv i A Y)

/-- The operation-free signature records precisely the structural part of a typed program. -/
private def sortsOnly (K : Type u) : Signature.{u} :=
  ⟨K, PEmpty, PEmpty, PEmpty, PEmpty, PEmpty.elim, PEmpty.elim, PEmpty.elim, PEmpty.elim⟩

/-- Embed the operation-free signature through a substitution's sort map.
This lets structural expression cases use the existing name-renaming evaluation API without primitive programs. -/
private def structuralNames (i : Substitution R S T) : SignatureNames (sortsOnly S.SortType) T :=
  ⟨i.onSort, PEmpty.elim, PEmpty.elim, PEmpty.elim, PEmpty.elim,
    (fun v => nomatch v), (fun v => nomatch v), (fun v => nomatch v), (fun v => nomatch v)⟩

/-- Every typed expression, including each side of each written Law, obeys substitution. -/
theorem eval_substitution (i : Substitution R S T) (A : TensorStructure R T)
    {X Y : TensorShape S.SortType} (e : TensorExpression R S X Y) :
    (shapeEquiv i A Y).toLinearMap.comp (e.eval (structurePullback i A)) =
      ((i.expression e).eval A).comp (shapeEquiv i A X).toLinearMap := by
  induction e with
  | id X => simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_id, LinearMap.id_comp]
  | zero X Y => simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_zero, LinearMap.zero_comp]
  | total f =>
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    exact PiTensorProduct.lift.tprod _
  | quantity q =>
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    exact PiTensorProduct.lift.tprod _
  | swap X Y => apply TensorProduct.ext'; intro x y; rfl
  | assoc X Y Z => apply TensorProduct.ext_threefold; intro x y z; rfl
  | assocInv X Y Z => apply TensorProduct.ext_threefold'; intro x y z; rfl
  | leftUnit X =>
    apply TensorProduct.ext'
    intro r x
    exact (shapeEquiv i A X).map_smul r x
  | rightUnit X =>
    apply TensorProduct.ext'
    intro x r
    exact (shapeEquiv i A X).map_smul r x
  | leftUnitInv X | rightUnitInv X => apply LinearMap.ext; intro x; rfl
  | emptyArguments => exact TensorExpression.eval_rename A (structuralNames i) .emptyArguments
  | emptyArgumentsInv => exact TensorExpression.eval_rename A (structuralNames i) .emptyArgumentsInv
  | singleArgument s => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.singleArgument (sig := sortsOnly S.SortType) s)
  | singleArgumentInv s => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.singleArgumentInv (sig := sortsOnly S.SortType) s)
  | permuteArguments e sorts => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.permuteArguments (sig := sortsOnly S.SortType) e sorts)
  | combineArguments e sorts => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.combineArguments (sig := sortsOnly S.SortType) e sorts)
  | splitArguments e sorts => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.splitArguments (sig := sortsOnly S.SortType) e sorts)
  | comp p q hp hq =>
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun hq (p.eval (structurePullback i A) x)).trans
      (congrArg ((i.expression q).eval A) (LinearMap.congr_fun hp x))
  | tensor p q hp hq =>
    apply TensorProduct.ext'
    intro x y
    exact congrArg₂ (TensorProduct.tmul R) (LinearMap.congr_fun hp x) (LinearMap.congr_fun hq y)
  | add p q hp hq =>
    simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | smul r p hp =>
    simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_smul, LinearMap.smul_comp, hp]


/-- A presentation of the full-domain tensor mode of Chapter 4. -/
structure Presentation (k : Type u) where
  signature : Signature.{u}
  fullDomain : FullDomainTensorSignature signature
  LawName : Type u
  law : LawName → TensorLaw k signature

/-- The actual full subcategory cut out by all required tensor equations. -/
def modelsProperty (P : Presentation k) (R : Type u) [CommRing R] [Algebra k R] :
    ObjectProperty (TensorStructure R P.signature) :=
  fun A => ∀ l, ((P.law l).mapScalars (algebraMap k R)).holds A

/-- Tensor structures over the coefficient algebra satisfying every Law of the presentation. -/
abbrev Models (P : Presentation k) (R : Type u) [CommRing R] [Algebra k R] :=
  (modelsProperty P R).FullSubcategory

/-- Package a typed pair of programs as its written equation. -/
def equation {k : Type u} {S : Signature.{u}} {X Y : TensorShape S.SortType}
    (e f : TensorExpression k S X Y) : TensorLaw k S := ⟨X, Y, e, f⟩

/-- Replace every primitive in both sides of a written tensor equation. -/
def Substitution.equation (i : Substitution k S T) (l : TensorLaw k S) : TensorLaw k T :=
  TensorTheory.equation (i.expression l.left) (i.expression l.right)

omit [CommRing k] in
/-- Substitution by signature names renames both sides of a tensor Law. -/
theorem Substitution.ofNames_equation (names : SignatureNames S T) (L : TensorLaw k S) :
    (Substitution.ofNames names).equation L = L.rename names := by
  exact congrArg₂ TensorTheory.equation (Substitution.ofNames_expression names L.left)
    (Substitution.ofNames_expression names L.right)

omit [CommRing k] in
/-- Equality of the written Laws is determined by their shapes and their two typed terms. -/
theorem tensorLaw_ext_heq {L M : TensorLaw k S}
    (hX : L.source = M.source) (hY : L.target = M.target)
    (he : HEq L.left M.left) (hf : HEq L.right M.right) : L = M := by
  cases L
  cases M
  cases hX
  cases hY
  cases he
  cases hf
  rfl

omit [CommRing k] in
/-- The identity written substitution fixes every Law, including its shape fields. -/
theorem substitution_equation_identity (L : TensorLaw k S) :
    (Substitution.ofNames (SignatureNames.identity S) : Substitution k S S).equation L = L := by
  exact tensorLaw_ext_heq (tensorShape_rename_id L.source) (tensorShape_rename_id L.target)
    (substitution_expression_identity L.left) (substitution_expression_identity L.right)

omit [CommRing k] in
/-- Equation translation composes with its recorded source/target transports. -/
theorem substitution_equation_comp (i : Substitution k S T) (j : Substitution k T W)
    (L : TensorLaw k S) : j.equation (i.equation L) = (j.comp i).equation L := by
  exact tensorLaw_ext_heq (tensorShape_rename_comp L.source i.onSort j.onSort)
    (tensorShape_rename_comp L.target i.onSort j.onSort)
    (substitution_expression_comp i j L.left) (substitution_expression_comp i j L.right)

/-- Labels on proof nodes distinguish structural rules from named required Laws. -/
inductive TensorRule
  | refl | symm | trans | comp | tensor | add | smul
  | idComp | compId | assoc | swapSwap | assocCancel | assocCancelRev
  | leftCancel | leftCancelRev | rightCancel | rightCancelRev
  | emptyCancel | emptyCancelRev | singleCancel | singleCancelRev
  | addComm | addAssoc | addZero | oneSmul | mulSmul | wiring
  | leftLinearAdd | rightLinearAdd | leftLinearSmul | rightLinearSmul
  | tensorLeftAdd | tensorRightAdd | tensorLeftSmul | tensorRightSmul | interchange
  | swapNaturality | assocNaturality | unitNaturality | smulAdd | addSmul | zeroSmul

/-- A chosen proof records the name of every required Law, and the rule and written
equation of every other node. Intermediate equations survive restriction as data. -/
inductive ProofTree (P : Presentation k) : Type u
  | required (name : P.LawName)
  | leaf (rule : TensorRule) (goal : TensorLaw k P.signature)
  | unary (rule : TensorRule) (goal : TensorLaw k P.signature) (child : ProofTree P)
  | binary (rule : TensorRule) (goal : TensorLaw k P.signature) (left right : ProofTree P)

/-- Replace required leaves by selected target trees and rewrite the programs at each node. -/
def ProofTree.translate {P Q : Presentation k} (laws : P.LawName → ProofTree Q)
    (program : TensorLaw k P.signature → TensorLaw k Q.signature) : ProofTree P → ProofTree Q
  | .required l => laws l
  | .leaf r e => .leaf r (program e)
  | .unary r e d => .unary r (program e) (d.translate laws program)
  | .binary r e d h => .binary r (program e) (d.translate laws program) (h.translate laws program)

/-- Sound structural generators are actual equations between expressions. No external
semantic equality proof is admitted as an inference node. -/
inductive StructuralEquation (k : Type u) [CommRing k] (S : Signature.{u}) :
    TensorRule → TensorLaw k S → Prop
  | idComp (e : TensorExpression k S X Y) : StructuralEquation k S .idComp (equation (.comp (.id _) e) e)
  | compId (e : TensorExpression k S X Y) : StructuralEquation k S .compId (equation (.comp e (.id _)) e)
  | assoc (a : TensorExpression k S X₀ X) (b : TensorExpression k S X Y) (c : TensorExpression k S Y Z) :
      StructuralEquation k S .assoc (equation (.comp (.comp a b) c) (.comp a (.comp b c)))
  | swapSwap X Y : StructuralEquation k S .swapSwap (equation (.comp (.swap X Y) (.swap Y X)) (.id _))
  | assocCancel X Y Z : StructuralEquation k S .assocCancel (equation (.comp (.assoc X Y Z) (.assocInv X Y Z)) (.id _))
  | assocCancelRev X Y Z : StructuralEquation k S .assocCancelRev (equation (.comp (.assocInv X Y Z) (.assoc X Y Z)) (.id _))
  | leftCancel X : StructuralEquation k S .leftCancel (equation (.comp (.leftUnit X) (.leftUnitInv X)) (.id _))
  | leftCancelRev X : StructuralEquation k S .leftCancelRev (equation (.comp (.leftUnitInv X) (.leftUnit X)) (.id _))
  | rightCancel X : StructuralEquation k S .rightCancel (equation (.comp (.rightUnit X) (.rightUnitInv X)) (.id _))
  | rightCancelRev X : StructuralEquation k S .rightCancelRev (equation (.comp (.rightUnitInv X) (.rightUnit X)) (.id _))
  | emptyCancel : StructuralEquation k S .emptyCancel (equation (.comp .emptyArguments .emptyArgumentsInv) (.id _))
  | emptyCancelRev : StructuralEquation k S .emptyCancelRev (equation (.comp .emptyArgumentsInv .emptyArguments) (.id _))
  | singleCancel s : StructuralEquation k S .singleCancel (equation (.comp (.singleArgument s) (.singleArgumentInv s)) (.id _))
  | singleCancelRev s : StructuralEquation k S .singleCancelRev (equation (.comp (.singleArgumentInv s) (.singleArgument s)) (.id _))
  | addComm (e f : TensorExpression k S X Y) : StructuralEquation k S .addComm (equation (.add e f) (.add f e))
  | addAssoc (e f g : TensorExpression k S X Y) :
      StructuralEquation k S .addAssoc (equation (.add (.add e f) g) (.add e (.add f g)))
  | addZero (e : TensorExpression k S X Y) : StructuralEquation k S .addZero (equation (.add e (.zero _ _)) e)
  | oneSmul (e : TensorExpression k S X Y) : StructuralEquation k S .oneSmul (equation (.smul 1 e) e)
  | mulSmul (a b : k) (e : TensorExpression k S X Y) :
      StructuralEquation k S .mulSmul (equation (.smul (a*b) e) (.smul a (.smul b e)))

  | wiring (e f : TensorExpression k S X Y) (h : SameWiring e f) :
      StructuralEquation k S .wiring (equation e f)
  | leftLinearAdd (e f : TensorExpression k S X Y) (g : TensorExpression k S Y Z) :
      StructuralEquation k S .leftLinearAdd (equation (.comp (.add e f) g) (.add (.comp e g) (.comp f g)))
  | rightLinearAdd (e : TensorExpression k S X Y) (f g : TensorExpression k S Y Z) :
      StructuralEquation k S .rightLinearAdd (equation (.comp e (.add f g)) (.add (.comp e f) (.comp e g)))
  | leftLinearSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S Y Z) :
      StructuralEquation k S .leftLinearSmul (equation (.comp (.smul a e) f) (.smul a (.comp e f)))
  | rightLinearSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S Y Z) :
      StructuralEquation k S .rightLinearSmul (equation (.comp e (.smul a f)) (.smul a (.comp e f)))
  | tensorLeftAdd (e f : TensorExpression k S X Y) (g : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorLeftAdd (equation (.tensor (.add e f) g) (.add (.tensor e g) (.tensor f g)))
  | tensorRightAdd (e : TensorExpression k S X Y) (f g : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorRightAdd (equation (.tensor e (.add f g)) (.add (.tensor e f) (.tensor e g)))
  | tensorLeftSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorLeftSmul (equation (.tensor (.smul a e) f) (.smul a (.tensor e f)))
  | tensorRightSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorRightSmul (equation (.tensor e (.smul a f)) (.smul a (.tensor e f)))
  | interchange (a : TensorExpression k S X Y) (b : TensorExpression k S Y Z)
      (c : TensorExpression k S X' Y') (d : TensorExpression k S Y' Z') :
      StructuralEquation k S .interchange
        (equation (.comp (.tensor a c) (.tensor b d)) (.tensor (.comp a b) (.comp c d)))
  | swapNaturality (a : TensorExpression k S X Y) (b : TensorExpression k S X' Y') :
      StructuralEquation k S .swapNaturality
        (equation (.comp (.tensor a b) (.swap _ _)) (.comp (.swap _ _) (.tensor b a)))
  | assocNaturality (a : TensorExpression k S X Y) (b : TensorExpression k S X' Y')
      (c : TensorExpression k S X'' Y'') :
      StructuralEquation k S .assocNaturality
        (equation (.comp (.tensor (.tensor a b) c) (.assoc _ _ _))
          (.comp (.assoc _ _ _) (.tensor a (.tensor b c))))
  | unitNaturality (a : TensorExpression k S X Y) :
      StructuralEquation k S .unitNaturality (equation (.comp (.tensor (.id .unit) a) (.leftUnit _))
        (.comp (.leftUnit _) a))
  | smulAdd (a : k) (e f : TensorExpression k S X Y) :
      StructuralEquation k S .smulAdd (equation (.smul a (.add e f)) (.add (.smul a e) (.smul a f)))
  | addSmul (a b : k) (e : TensorExpression k S X Y) :
      StructuralEquation k S .addSmul (equation (.smul (a+b) e) (.add (.smul a e) (.smul b e)))
  | zeroSmul (e : TensorExpression k S X Y) :
      StructuralEquation k S .zeroSmul (equation (.smul 0 e) (.zero _ _))

/-- Check the named inference and every input/output equation of the selected tree. -/
inductive Valid (P : Presentation k) : ProofTree P → TensorLaw k P.signature → Prop
  | required (l) : Valid P (.required l) (P.law l)
  | refl (e : TensorExpression k P.signature X Y) : Valid P (.leaf .refl (equation e e)) (equation e e)
  | structural (h : StructuralEquation k P.signature r L) : Valid P (.leaf r L) L
  | symm : Valid P d (equation e f) → Valid P (.unary .symm (equation f e) d) (equation f e)
  | trans : Valid P d (equation e f) → Valid P h (equation f g) →
      Valid P (.binary .trans (equation e g) d h) (equation e g)
  | comp : Valid P d (equation e e') → Valid P h (equation f f') →
      Valid P (.binary .comp (equation (.comp e f) (.comp e' f')) d h) (equation (.comp e f) (.comp e' f'))
  | tensor : Valid P d (equation e e') → Valid P h (equation f f') →
      Valid P (.binary .tensor (equation (.tensor e f) (.tensor e' f')) d h) (equation (.tensor e f) (.tensor e' f'))
  | add : Valid P d (equation e e') → Valid P h (equation f f') →
      Valid P (.binary .add (equation (.add e f) (.add e' f')) d h) (equation (.add e f) (.add e' f'))
  | smul (a : k) : Valid P d (equation e f) →
      Valid P (.unary .smul (equation (.smul a e) (.smul a f)) d) (equation (.smul a e) (.smul a f))

/-- Equation derivations retain their actual syntax independently of the proof that it checks. -/
abbrev Derives (P : Presentation k) {X Y} (e f : TensorExpression k P.signature X Y) :=
  { d : ProofTree P // Valid P d (equation e f) }

/-- The port equivalence underlying type renaming; this does not inspect a model. -/
private def tensorPortsRename (f : S.SortType → T.SortType) :
    (X : TensorShape S.SortType) → Ports X ≃ Ports (X.rename f)
  | .unit => Equiv.refl _
  | .sort _ => Equiv.refl _
  | .arguments Γ => TensorPosition.mapEquiv f Γ
  | .tensor X Y => Equiv.sumCongr (tensorPortsRename f X) (tensorPortsRename f Y)

omit [CommRing k] in
/-- Substitution preserves a computed structural routing. The hypothesis is essential:
a primitive may itself be replaced by a structural program. -/
private theorem wiring_substitution (i : Substitution k S T)
    {X Y : TensorShape S.SortType} (e : TensorExpression k S X Y)
    (w : Ports X ≃ Ports Y) (hw : wiring e = some w) :
    wiring (i.expression e) = some
      ((tensorPortsRename i.onSort X).symm.trans (w.trans (tensorPortsRename i.onSort Y))) := by
  induction e with
  | id X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | zero => cases hw
  | total => cases hw
  | quantity => cases hw
  | swap X Y =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      cases p with
      | inl p => exact congrArg Sum.inr ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      | inr p => exact congrArg Sum.inl ((tensorPortsRename i.onSort Y).apply_symm_apply p).symm
  | assoc X Y Z =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with (p | p) | p
      · exact congrArg Sum.inl ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      · exact congrArg (fun q => Sum.inr (Sum.inl q)) ((tensorPortsRename i.onSort Y).apply_symm_apply p).symm
      · exact congrArg (fun q => Sum.inr (Sum.inr q)) ((tensorPortsRename i.onSort Z).apply_symm_apply p).symm
  | assocInv X Y Z =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with p | (p | p)
      · exact congrArg (fun q => Sum.inl (Sum.inl q)) ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      · exact congrArg (fun q => Sum.inl (Sum.inr q)) ((tensorPortsRename i.onSort Y).apply_symm_apply p).symm
      · exact congrArg Sum.inr ((tensorPortsRename i.onSort Z).apply_symm_apply p).symm
  | leftUnit X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with p | p
      · exact PEmpty.elim p
      · exact ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | leftUnitInv X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact congrArg Sum.inr ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | rightUnit X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with p | p
      · exact ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      · exact PEmpty.elim p
  | rightUnitInv X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact congrArg Sum.inl ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | emptyArguments =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact PEmpty.elim p
  | emptyArgumentsInv =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      rintro ⟨_, p⟩
      exact nomatch p
  | singleArgument s =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      cases p
      rfl
  | singleArgumentInv s =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact Subsingleton.elim _ _
  | permuteArguments e sorts =>
      cases Option.some.inj hw
      rfl
  | combineArguments e sorts =>
      cases Option.some.inj hw
      rfl
  | splitArguments e sorts =>
      cases Option.some.inj hw
      apply congrArg some
      apply Equiv.ext
      intro p
      rfl
  | comp a b iha ihb =>
      cases ha : wiring a with
      | none => simp only [wiring, ha] at hw; cases hw
      | some wa =>
          cases hb : wiring b with
          | none => simp only [wiring, ha, hb] at hw; cases hw
          | some wb =>
              have hww : wa.trans wb = w := by
                apply Option.some.inj
                simpa only [wiring, ha, hb] using hw
              subst w
              change (do
                let va ← wiring (i.expression a)
                let vb ← wiring (i.expression b)
                pure (va.trans vb)) = _
              rw [iha wa ha, ihb wb hb]
              apply congrArg some
              apply Equiv.ext
              intro p
              simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  | tensor a b iha ihb =>
      cases ha : wiring a with
      | none => simp only [wiring, ha] at hw; cases hw
      | some wa =>
          cases hb : wiring b with
          | none => simp only [wiring, ha, hb] at hw; cases hw
          | some wb =>
              have hww : Equiv.sumCongr wa wb = w := by
                apply Option.some.inj
                simpa only [wiring, ha, hb] using hw
              subst w
              change (do
                let va ← wiring (i.expression a)
                let vb ← wiring (i.expression b)
                pure (Equiv.sumCongr va vb)) = _
              rw [iha wa ha, ihb wb hb]
              apply congrArg some
              apply Equiv.ext
              intro p
              cases p <;> rfl
  | add => cases hw
  | smul => cases hw

omit [CommRing k] in
/-- Expose when sequential composition has a structural wiring: both factors must
have one. This Boolean criterion supports reflection of wiring under declaration renaming. -/
private theorem wiring_comp_isSome {X Y Z : TensorShape S.SortType}
    (a : TensorExpression k S X Y) (b : TensorExpression k S Y Z) :
    (wiring (.comp a b)).isSome = ((wiring a).isSome && (wiring b).isSome) := by
  cases ha : wiring a <;> cases hb : wiring b <;> simp only [wiring, ha, hb] <;> rfl

omit [CommRing k] in
/-- Expose when a tensor expression has structural wiring: each tensor factor
must have one. This handles the parallel case in the renaming-reflection induction. -/
private theorem wiring_tensor_isSome {X X' Y Y' : TensorShape S.SortType}
    (a : TensorExpression k S X X') (b : TensorExpression k S Y Y') :
    (wiring (.tensor a b)).isSome = ((wiring a).isSome && (wiring b).isSome) := by
  cases ha : wiring a <;> cases hb : wiring b <;> simp only [wiring, ha, hb] <;> rfl

omit [CommRing k] in
/-- Keep the existence of structural wiring unchanged under an arity cast.
This removes the dependent casts attached to renamed primitive operations in the reflection proof. -/
private theorem wiringArityCast_isSome {a b : Arity T.SortType} (h : a = b)
    (e : TensorExpression k T (.arguments a.inputs) (.sort a.output)) :
    (wiring (cast (congrArg (fun c : Arity T.SortType =>
      TensorExpression k T (.arguments c.inputs) (.sort c.output)) h) e)).isSome =
      (wiring e).isSome := by
  cases h
  rfl

omit [CommRing k] in
/-- Show that declaration renaming preserves and reflects the presence of structural
wiring. The proof tracks constructors, so a sort map may identify sorts without losing argument positions. -/
private theorem wiring_isSome_rename (n : SignatureNames S T) {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) : (wiring (e.rename n)).isSome = (wiring e).isSome := by
  induction e with
  | total f =>
      exact wiringArityCast_isSome (T := T) (k := k) (n.totalArity f).symm
        (TensorExpression.total (R := k) (n.onTotal f))
  | quantity q =>
      exact wiringArityCast_isSome (T := T) (k := k) (n.quantityArity q).symm
        (TensorExpression.quantity (R := k) (n.onQuantity q))
  | comp a b ha hb =>
      simp only [TensorExpression.rename, wiring_comp_isSome, ha, hb]
  | tensor a b ha hb =>
      exact (wiring_tensor_isSome (a.rename n) (b.rename n)).trans
        ((congrArg₂ Bool.and ha hb).trans (wiring_tensor_isSome a b).symm)
  | _ => rfl

omit [CommRing k] in
/-- Renaming primitive declarations reflects equality of structural wirings.
Each argument position is preserved, even when the sort map identifies sorts. -/
theorem sameWiring_of_rename (n : SignatureNames S T) {X Y : TensorShape S.SortType}
    {e f : TensorExpression k S X Y} (h : SameWiring (e.rename n) (f.rename n)) :
    SameWiring e f := by
  obtain ⟨w, he, hf⟩ := h
  have reflectRoute (a : TensorExpression k S X Y) (ha : wiring (a.rename n) = some w) :
      ∃ v, wiring a = some v ∧
        (Equiv.equivCongr (tensorPortsRename (S := S) (T := T) n.onSort X)
          (tensorPortsRename (S := S) (T := T) n.onSort Y)) v = w := by
    have hs : (wiring a).isSome :=
      (wiring_isSome_rename n a).symm.trans (congrArg Option.isSome ha)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    have hr := wiring_substitution (Substitution.ofNames n) a v hv
    rw [Substitution.ofNames_expression, ha] at hr
    refine ⟨v, hv, ?_⟩
    exact (Option.some.inj hr).symm
  obtain ⟨v, hv, hvw⟩ := reflectRoute e he
  obtain ⟨u, hu, huw⟩ := reflectRoute f hf
  have vu := (Equiv.equivCongr (tensorPortsRename (S := S) (T := T) n.onSort X)
    (tensorPortsRename (S := S) (T := T) n.onSort Y)).injective (hvw.trans huw.symm)
  exact ⟨v, hv, hu.trans (congrArg some vu.symm)⟩

omit [CommRing k] in
/-- A common computed routing remains common after typed substitution. -/
private theorem sameWiring_substitution (i : Substitution k S T)
    {X Y : TensorShape S.SortType} {e f : TensorExpression k S X Y}
    (h : SameWiring e f) : SameWiring (i.expression e) (i.expression f) := by
  obtain ⟨w, he, hf⟩ := h
  exact ⟨_, wiring_substitution i e w he, wiring_substitution i f w hf⟩

/-- Every structural equation is stable under typed substitution of its programs. -/
theorem structuralEquation_substitution (i : Substitution k S T)
    {r : TensorRule} {L : TensorLaw k S} (h : StructuralEquation k S r L) :
    StructuralEquation k T r (i.equation L) := by
  cases h with
  | idComp e => exact .idComp _
  | compId e => exact .compId _
  | assoc a b c => exact .assoc _ _ _
  | swapSwap X Y => exact .swapSwap _ _
  | assocCancel X Y Z => exact .assocCancel _ _ _
  | assocCancelRev X Y Z => exact .assocCancelRev _ _ _
  | leftCancel X => exact .leftCancel _
  | leftCancelRev X => exact .leftCancelRev _
  | rightCancel X => exact .rightCancel _
  | rightCancelRev X => exact .rightCancelRev _
  | emptyCancel => exact .emptyCancel
  | emptyCancelRev => exact .emptyCancelRev
  | singleCancel s => exact .singleCancel _
  | singleCancelRev s => exact .singleCancelRev _
  | addComm e f => exact .addComm _ _
  | addAssoc e f g => exact .addAssoc _ _ _
  | addZero e => exact .addZero _
  | oneSmul e => exact .oneSmul _
  | mulSmul a b e => exact .mulSmul _ _ _
  | wiring e f he => exact .wiring _ _ (sameWiring_substitution i he)
  | leftLinearAdd e f g => exact .leftLinearAdd _ _ _
  | rightLinearAdd e f g => exact .rightLinearAdd _ _ _
  | leftLinearSmul a e f => exact .leftLinearSmul _ _ _
  | rightLinearSmul a e f => exact .rightLinearSmul _ _ _
  | tensorLeftAdd e f g => exact .tensorLeftAdd _ _ _
  | tensorRightAdd e f g => exact .tensorRightAdd _ _ _
  | tensorLeftSmul a e f => exact .tensorLeftSmul _ _ _
  | tensorRightSmul a e f => exact .tensorRightSmul _ _ _
  | interchange a b c d => exact .interchange _ _ _ _
  | swapNaturality a b => exact .swapNaturality _ _
  | assocNaturality a b c => exact .assocNaturality _ _ _
  | unitNaturality a => exact .unitNaturality _
  | smulAdd a e f => exact .smulAdd _ _ _
  | addSmul a b e => exact .addSmul _ _ _
  | zeroSmul e => exact .zeroSmul _

/-- A selected proof tree remains valid when all required leaves are replaced by
selected proofs of the translated Laws. This preserves the actual tree data. -/
theorem valid_substitution {P Q : Presentation k}
    (i : Substitution k P.signature Q.signature)
    (laws : P.LawName → ProofTree Q)
    (hlaws : ∀ l, Valid Q (laws l) (i.equation (P.law l)))
    {d : ProofTree P} {L : TensorLaw k P.signature} (h : Valid P d L) :
    Valid Q (d.translate laws i.equation) (i.equation L) := by
  induction h with
  | required l => exact hlaws l
  | refl e => exact .refl _
  | structural h => exact .structural (structuralEquation_substitution i h)
  | symm h ih => exact .symm ih
  | trans h h' ih ih' => exact .trans ih ih'
  | comp h h' ih ih' => exact .comp ih ih'
  | tensor h h' ih ih' => exact .tensor ih ih'
  | add h h' ih ih' => exact .add ih ih'
  | smul a h ih => exact .smul a ih

/-- Reflexive, symmetric, and transitive derivations retain their chosen trees. -/
private def tensorDerivesRefl {P : Presentation k} {X Y}
    (e : TensorExpression k P.signature X Y) : Derives P e e :=
  ⟨.leaf .refl (equation e e), .refl e⟩

/-- Reverse a chosen tensor derivation by adding an explicit symmetry node.
Retaining the original subtree provides proof data for symmetric comparison of interpretations. -/
private def tensorDerivesSymm {P : Presentation k} {X Y}
    {e f : TensorExpression k P.signature X Y} (d : Derives P e f) : Derives P f e :=
  ⟨.unary .symm (equation f e) d.val, .symm d.property⟩

/-- Join two chosen tensor derivations with an explicit transitivity node.
This retains both subtrees when composing derivable comparisons of replacement programs. -/
private def tensorDerivesTrans {P : Presentation k} {X Y}
    {e f g : TensorExpression k P.signature X Y}
    (d : Derives P e f) (h : Derives P f g) : Derives P e g :=
  ⟨.binary .trans (equation e g) d.val h.val, .trans d.property h.property⟩

/-- Keep the structural routing of an expression unchanged when mapping its scalars.
This transfers same-wiring soundness to every coefficient algebra used in model semantics. -/
private theorem wiring_mapScalars (b : k →+* R) {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) : wiring (e.mapScalars b) = wiring e := by
  induction e <;> simp_all only [TensorExpression.mapScalars, wiring]

/-- Interpret every structural equation after a scalar map in an arbitrary tensor
structure. This discharges the structural leaves of derivation soundness without assuming presentation Laws. -/
private theorem structural_sound {r l} (h : StructuralEquation k S r l)
    (b : k →+* R) (A : TensorStructure R S) : (l.mapScalars b).holds A := by
  cases h with
  | wiring e f h =>
    obtain ⟨w, he, hf⟩ := h
    exact SameWiring.sound ⟨w, (wiring_mapScalars b e).trans he, (wiring_mapScalars b f).trans hf⟩ A
  | swapNaturality a b' => apply TensorProduct.ext'; intro x y; rfl
  | assocNaturality a b' c => apply TensorProduct.ext_threefold; intro x y z; rfl
  | unitNaturality a =>
    apply TensorProduct.ext'
    intro r x
    exact (map_smul ((a.mapScalars b).eval A) r x).symm
  | interchange a b' c d => exact (TensorProduct.map_comp _ _ _ _).symm
  | swapSwap X Y => exact TensorProduct.comm_comp_comm _ _ _
  | assocCancel X Y Z => exact LinearEquiv.symm_comp _
  | assocCancelRev X Y Z => exact LinearEquiv.comp_symm _
  | leftCancel X => exact LinearEquiv.symm_comp _
  | leftCancelRev X => exact LinearEquiv.comp_symm _
  | rightCancel X => exact LinearEquiv.symm_comp _
  | rightCancelRev X => exact LinearEquiv.comp_symm _
  | emptyCancel => exact TensorExpression.emptyArguments_roundtrip A
  | emptyCancelRev => exact LinearEquiv.symm_comp _
  | singleCancel s => exact LinearEquiv.comp_symm _
  | singleCancelRev s => exact LinearEquiv.symm_comp _
  | idComp e => exact LinearMap.comp_id _
  | compId e => exact LinearMap.id_comp _
  | assoc a b' c => rfl
  | leftLinearAdd e f g => exact LinearMap.comp_add _ _ _
  | rightLinearAdd e f g => exact LinearMap.add_comp _ _ _
  | leftLinearSmul a e f => exact LinearMap.comp_smul _ _ _
  | rightLinearSmul a e f => exact LinearMap.smul_comp _ _ _
  | tensorLeftAdd e f g => exact TensorProduct.map_add_left _ _ _
  | tensorRightAdd e f g => exact TensorProduct.map_add_right _ _ _
  | tensorLeftSmul a e f => exact TensorProduct.map_smul_left _ _ _
  | tensorRightSmul a e f => exact TensorProduct.map_smul_right _ _ _
  | addComm e f => exact add_comm _ _
  | addAssoc e f g => exact add_assoc _ _ _
  | addZero e => exact add_zero _
  | oneSmul e | mulSmul _ _ e | smulAdd _ e _ | addSmul _ _ e | zeroSmul e =>
    simp only [equation, TensorLaw.holds, TensorLaw.mapScalars, TensorExpression.mapScalars,
      TensorExpression.eval, map_one, map_mul, map_add, map_zero, one_smul, mul_smul, smul_add,
      add_smul, zero_smul]

/-- Soundness is a consequence of checking the tree, over every coefficient algebra. -/
theorem Valid.sound {P : Presentation k} {d : ProofTree P} {l : TensorLaw k P.signature}
    (h : Valid P d l) (R : Type u) [CommRing R] [Algebra k R] (A : Models P R) :
    (l.mapScalars (algebraMap k R)).holds A.obj := by
  induction h with
  | required l => exact A.property l
  | refl e => rfl
  | structural h => exact structural_sound h _ A.obj
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | comp _ _ ih jh => exact congrArg₂ (fun a b => LinearMap.comp b a) ih jh
  | tensor _ _ ih jh => exact congrArg₂ TensorProduct.map ih jh
  | add _ _ ih jh => exact congrArg₂ (· + ·) ih jh
  | smul a _ ih => exact congrArg (algebraMap k R a • ·) ih


/-- A theory translation supplies the written replacement programs and discharges the translated Laws. -/
structure Interpretation (P Q : Presentation k) extends Substitution k P.signature Q.signature where
  lawProof (l : P.LawName) : Derives Q (toSubstitution.expression (P.law l).left)
    (toSubstitution.expression (P.law l).right)

/-- Commute written program substitution with mapping coefficients.
This connects a translated Law proof over the ground ring to the replacement evaluated in a coefficient model. -/
private theorem expression_mapScalars (i : Substitution k S T) (b : k →+* R)
    {X Y} (e : TensorExpression k S X Y) :
    (i.mapScalars b).expression (e.mapScalars b) = (i.expression e).mapScalars b := by
  induction e <;> simp_all only [Substitution.expression, Substitution.mapScalars, TensorExpression.mapScalars]

/-- Pull the actual Law objects and every fixed-coefficient linear morphism back. -/
def modelPullback {P Q : Presentation k} (i : Interpretation P Q)
    (R : Type u) [CommRing R] [Algebra k R] : Models Q R ⥤ Models P R :=
  (modelsProperty P R).lift ((modelsProperty Q R).ι ⋙ pullback (i.toSubstitution.mapScalars (algebraMap k R)))
    (by
      intro A l
      let j := i.toSubstitution.mapScalars (algebraMap k R)
      have sound := (i.lawProof l).property.sound R A
      change (((i.toSubstitution.expression (P.law l).left).mapScalars _).eval _) =
        (((i.toSubstitution.expression (P.law l).right).mapScalars _).eval _) at sound
      rw [← expression_mapScalars, ← expression_mapScalars] at sound
      apply LinearMap.ext
      intro x
      apply (shapeEquiv j A.obj (P.law l).target).injective
      exact (LinearMap.congr_fun (eval_substitution j A.obj ((P.law l).left.mapScalars _)) x).trans
        ((LinearMap.congr_fun sound _).trans
          (LinearMap.congr_fun (eval_substitution j A.obj ((P.law l).right.mapScalars _)) x).symm))


/-- Compare tensor reducts using their carrier modules and heterogeneous operation
fields. This avoids requiring definitional agreement of dependent operation types in functor equalities. -/
private theorem structure_ext {A B : TensorStructure R S} (hc : A.carrier = B.carrier)
    (ht : HEq A.total B.total) (hq : HEq A.quantity B.quantity) : A = B := by
  cases A
  cases B
  cases hc
  cases ht
  cases hq
  rfl

/-- A name-only context uses exactly Part II's actual primitive restriction. -/
theorem structurePullback_ofNames (names : SignatureNames S T) (A : TensorStructure R T) :
    structurePullback (Substitution.ofNames names) A = A.restrict names := by
  refine structure_ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext f
    apply MultilinearMap.ext
    exact TensorExpression.eval_rename_total_tprod A names f
  · apply heq_of_eq
    funext q
    apply MultilinearMap.ext
    exact TensorExpression.eval_rename_quantity_tprod A names q


/-- Recover equality of structure morphisms after transporting both endpoint structures
from equality of their sort maps. This supplies morphism comparisons for the tensor reduct coherence laws. -/
private theorem hom_heq {A B A' B' : TensorStructure R S} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f.onSort g.onSort) : HEq f g := by
  subst A' B'
  exact heq_of_eq (TensorStructure.Hom.ext (eq_of_heq h))

/-- Reindexing tensor arguments by the identity sort map fixes every tuple. -/
theorem renamed_id {K : Type u} (M : K → ModuleCat.{u} R) (a : Arity K)
    (h : ⟨a.inputs.map id, id a.output⟩ = a) (x : ∀ i : TensorPosition a.inputs, M i.1) :
    reindexedTensorArguments id M h x = x := by
  let renamed := fun (i : TensorPosition (a.inputs.map id)) =>
    Var.reindex id (C := fun t => (M t : Type u)) (fun j => x ⟨_,j⟩) i.2
  have move {b : Arity K} (hb : ⟨a.inputs.map id, id a.output⟩ = b) (s) (v : Var b.inputs s) :
      reindexedTensorArguments id M hb x ⟨s,v⟩ =
        renamed ⟨s,Renaming.castContext (congrArg Arity.inputs hb).symm v⟩ := by
    subst b
    rw [RealizationFamilies.reindexedTensorArguments_eq_reindex]
    rfl
  funext ⟨s,v⟩
  rw [move]
  have hv : Renaming.castContext (congrArg Arity.inputs h).symm v = v.mapSorts id := by
    exact (congrFun (congrFun (@Renaming.mapSorts_id_eq_castContext K a.inputs) s) v).symm
  rw [hv]
  exact Var.reindex_mapSorts id _ _

/-- Cancel primitive restriction along identity names on a tensor structure.
The ordered-argument identity calculation gives the object component of the tensor pullback unit law. -/
private theorem restrict_identity_obj (A : TensorStructure R S) :
    A.restrict (SignatureNames.identity S) = A := by
  refine structure_ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext f
    apply MultilinearMap.ext
    intro x
    rw [TensorStructure.restrict_total_apply]
    change cast _ (A.total f (reindexedTensorArguments id A.carrier _ x)) = A.total f x
    rw [renamed_id]
    rfl
  · apply heq_of_eq
    funext q
    apply MultilinearMap.ext
    intro x
    rw [TensorStructure.restrict_quantity_apply]
    change cast _ (A.quantity q (reindexedTensorArguments id A.carrier _ x)) = A.quantity q x
    rw [renamed_id]
    rfl

/-- Setting 7.1 tensor unit. Identity naming fixes structures and carrier maps, giving the functor
equality used to build the unit comparison. -/
theorem pullback_id : pullback (Substitution.ofNames (k := R) (SignatureNames.identity S)) =
    𝟭 (TensorStructure R S) := by
  have ho (A : TensorStructure R S) :=
    (structurePullback_ofNames (SignatureNames.identity S) A).trans (restrict_identity_obj A)
  exact Functor.hext ho (fun A B f => hom_heq (ho A) (ho B) HEq.rfl)


/-- Express a replacement operation directly as evaluation on a renamed pure tuple.
This is the computational interface used in composition and scalar-extension comparisons of tensor reducts. -/
private theorem operation_apply (A : TensorStructure R T) (f : S.SortType → T.SortType) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output)))
    (x : ∀ i : TensorPosition a.inputs, A.carrier (f i.1)) :
    operation A f a e x = e.eval A (PiTensorProduct.tprod R (renameArguments A f a.inputs x)) := by
  change e.eval A (renamedArgumentsEquiv A f a.inputs _) = _
  exact congrArg (e.eval A) (renamedArgumentsEquiv_tprod (S := S) A f a.inputs x)

/-- Compare evaluation on pure tuples across equal ordered contexts and matching
programs. The positionwise compatibility premise records exactly how each input crosses the context cast. -/
private theorem eval_argument_transport (A : TensorStructure R W) {Γ Δ : List W.SortType}
    (h : Γ = Δ) {s : W.SortType}
    {a : TensorExpression R W (.arguments Γ) (.sort s)}
    {b : TensorExpression R W (.arguments Δ) (.sort s)}
    (hab : HEq a b) (x : ∀ i : TensorPosition Γ, A.carrier i.1) (y : ∀ i : TensorPosition Δ, A.carrier i.1)
    (hw : ∀ t (v : Var Γ t), x ⟨t,v⟩ = y ⟨t, Renaming.castContext h v⟩) :
    a.eval A (PiTensorProduct.tprod R x) = b.eval A (PiTensorProduct.tprod R y) := by
  subst Δ
  cases hab
  exact congrArg (fun z => a.eval A (PiTensorProduct.tprod R z)) (funext fun i => hw i.1 i.2)

/-- Compare nested replacement operations with one composite program on pure tuples.
The heterogeneous program comparison absorbs the list-map transport, allowing arbitrary sort maps. -/
private theorem operation_comp (i : Substitution R S T) (j : Substitution R T W)
    (A : TensorStructure R W) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map i.onSort)) (.sort (i.onSort a.output)))
    (b : TensorExpression R W (.arguments (a.inputs.map (j.onSort ∘ i.onSort))) (.sort (j.onSort (i.onSort a.output))))
    (hb : HEq (j.expression e) b) :
    operation (structurePullback j A) i.onSort a e = operation A (j.onSort ∘ i.onSort) a b := by
  apply MultilinearMap.ext
  intro x
  refine (operation_apply (S := S) (structurePullback j A) i.onSort a e x).trans
    (Eq.trans ?_ (operation_apply (S := S) A (j.onSort ∘ i.onSort) a b x).symm)
  let y := renameArguments (structurePullback j A) i.onSort a.inputs x
  have hs := LinearMap.congr_fun (eval_substitution j A e) (PiTensorProduct.tprod R y)
  change e.eval (structurePullback j A) (PiTensorProduct.tprod R y) =
    (j.expression e).eval A (renamedArgumentsEquiv A j.onSort _ (PiTensorProduct.tprod R y)) at hs
  rw [renamedArgumentsEquiv_tprod (S := T) A j.onSort (a.inputs.map i.onSort) y] at hs
  refine hs.trans (eval_argument_transport A List.map_map hb _ _ ?_)
  intro t v
  let agrees {t} (v : Var ((a.inputs.map i.onSort).map j.onSort) t) :=
    renameArguments A j.onSort _ y ⟨t,v⟩ =
      renameArguments A (j.onSort ∘ i.onSort) _ x ⟨t,Renaming.castContext List.map_map v⟩
  change agrees v
  refine Var.forall_mapSorts j.onSort (P := fun v => agrees v) ?_ v
  intro t' v'
  refine Var.forall_mapSorts i.onSort (P := fun v => agrees (v.mapSorts j.onSort)) ?_ v'
  intro s w
  dsimp only [agrees]
  rw [Renaming.castContext_mapSorts_twice, renameArguments_mapSorts]
  exact (renameArguments_mapSorts (S := S) (structurePullback j A) i.onSort w x).trans
    (renameArguments_mapSorts (S := S) A (j.onSort ∘ i.onSort) w x).symm


omit [CommRing R] in
/-- Expose a substituted primitive program with its input list flattened to the
composite sort map. This provides the transport witness needed by the operation-composition calculation. -/
private theorem expression_comp_program {f : S.SortType → T.SortType} (j : Substitution R T W)
    (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    HEq (j.expression e)
      (show TensorExpression R W (.arguments (a.inputs.map (j.onSort ∘ f))) (.sort (j.onSort (f a.output)))
       from by simpa only [TensorShape.rename, List.map_map] using j.expression e) := by
  exact (cast_heq _ _).symm

/-- Composite translations evaluate on the same carriers and all their maps. -/
theorem pullback_comp (i : Substitution R S T) (j : Substitution R T W) :
    pullback j ⋙ pullback i = pullback (j.comp i) := by
  have ho (A : TensorStructure R W) : structurePullback i (structurePullback j A) =
      structurePullback (j.comp i) A := by
    refine structure_ext ?_ ?_ ?_
    · rfl
    · exact heq_of_eq (funext fun f => operation_comp i j A _ (i.total f) _
        (expression_comp_program j _ (i.total f)))
    · exact heq_of_eq (funext fun q => operation_comp i j A _ (i.quantity q) _
        (expression_comp_program j _ (i.quantity q)))
  exact Functor.hext ho (fun A B f => hom_heq (ho A) (ho B) HEq.rfl)


/-- Commute evaluation of a replacement operation with scalar extension on arbitrary
modules. Checking unit pure tuples connects expression base change with ordered input reindexing. -/
private theorem operation_extend [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (a : Arity S.SortType) (e : TensorExpression k T (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    extendOperation k (A.carrier ∘ f) R (operation A f a e) =
      operation (extendStructure k R A) f a (e.mapScalars (algebraMap k R)) := by
  apply multilinear_ext_unit k (A.carrier ∘ f) R (P := (extendStructure k R A).carrier (f a.output))
  intro x
  refine (extendOperation_unit k (A.carrier ∘ f) R (operation A f a e) x).trans ?_
  let y := renameArguments A f a.inputs x
  have h₁ := congrArg (fun z => (1 : R) ⊗ₜ[k] z) (operation_apply A f a e x)
  have h₂ := operation_apply (extendStructure k R A) f a (e.mapScalars (algebraMap k R))
    (fun n => (1 : R) ⊗ₜ[k] x n)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have hy : renameArguments (extendStructure k R A) f a.inputs (fun n => (1 : R) ⊗ₜ[k] x n) =
      fun n => (1 : R) ⊗ₜ[k] y n :=
    RealizationFamilies.reindexedTensorArguments_unit (S := R) f A.carrier (a := a) rfl x
  rw [hy]
  have he := LinearMap.congr_fun (eval_mapScalars_eq_extendShapeMap (R := R) A e)
    (PiTensorProduct.tprod R (fun n => (1 : R) ⊗ₜ[k] y n))
  refine Eq.trans ?_ he.symm
  have hs := extendShapeMap_unit (R := R) A (X := .arguments (a.inputs.map f)) (Y := .sort (f a.output))
    (e.eval A) (PiTensorProduct.tprod k y)
  exact hs.symm.trans (congrArg (extendShapeMap A (X := .arguments (a.inputs.map f))
    (Y := .sort (f a.output)) (e.eval A)) (inputTensorBaseChange_unit_tprod k A.carrier R _ y))


/-- Proposition 4.10 applies before or after typed substitution on arbitrary modules. -/
theorem coefficient_square [Algebra k R] (i : Substitution k S T) :
    pullback i ⋙ extendStructureFunctor k R S =
      extendStructureFunctor k R T ⋙ pullback (i.mapScalars (algebraMap k R)) := by
  have ho (A : TensorStructure k T) : extendStructure k R (structurePullback i A) =
      structurePullback (i.mapScalars (algebraMap k R)) (extendStructure k R A) := by
    refine structure_ext ?_ ?_ ?_
    · rfl
    · exact heq_of_eq (funext fun f => operation_extend A i.onSort _ (i.total f))
    · exact heq_of_eq (funext fun q => operation_extend A i.onSort _ (i.quantity q))
  exact Functor.hext ho (fun A B f => hom_heq (ho A) (ho B) HEq.rfl)


/-- The natural isomorphism commuting scalar extension with tensor substitution. -/
def interchange [Algebra k R] (i : Substitution k S T) :
    pullback i ⋙ extendStructureFunctor k R S ≅
      extendStructureFunctor k R T ⋙ pullback (i.mapScalars (algebraMap k R)) :=
  eqToIso (coefficient_square i)

/-- The square for supported substitutions and selected declaration names.
The hypothesis compares the two written substitutions on retained declarations. -/
theorem context_square {S' T' : Signature.{u}} (i : Substitution R S T) (i' : Substitution R S' T')
    (s : SignatureNames S' S) (t : SignatureNames T' T)
    (retained : i.comp (.ofNames s) = (Substitution.ofNames t).comp i') :
    pullback i ⋙ pullback (.ofNames s) = pullback (.ofNames t) ⋙ pullback i' := by
  rw [pullback_comp, retained, ← pullback_comp]

/-- Identity and composition of permitted interpretations are the identity programs
and actual substitution of their written replacements. -/
def Interpretation.identity (P : Presentation k) : Interpretation P P where
  toSubstitution := .ofNames (SignatureNames.identity _)
  lawProof l := ⟨.required l, by
    change Valid P (.required l)
      ((Substitution.ofNames (SignatureNames.identity P.signature) :
        Substitution k P.signature P.signature).equation (P.law l))
    rw [substitution_equation_identity]
    exact .required l⟩

/-- Compose permitted interpretations by substituting programs and translating the chosen Law proofs. -/
def Interpretation.comp {P Q W : Presentation k} (j : Interpretation Q W) (i : Interpretation P Q) :
    Interpretation P W where
  toSubstitution := j.toSubstitution.comp i.toSubstitution
  lawProof l := ⟨(i.lawProof l).val.translate (fun n => (j.lawProof n).val)
      j.toSubstitution.equation, by
    have h := valid_substitution j.toSubstitution (fun n => (j.lawProof n).val)
      (fun n => (j.lawProof n).property) (i.lawProof l).property
    change Valid W _ (j.toSubstitution.equation (i.toSubstitution.equation (P.law l))) at h
    change Valid W _ ((j.toSubstitution.comp i.toSubstitution).equation (P.law l))
    rw [← substitution_equation_comp i.toSubstitution j.toSubstitution (P.law l)]
    exact h⟩

/-- Two programs are identified when their replacement terms agree by the target
equations, after identifying their sort maps. -/
structure ComparisonWitness {P Q : Presentation k} (i j : Interpretation P Q) where
  sorts : i.onSort = j.onSort
  total (f) : Derives Q (sorts ▸ i.total f) (j.total f)
  quantity (q) : Derives Q (sorts ▸ i.quantity q) (j.quantity q)

/-- Two interpretations are equivalent when their primitive programs have a derivable comparison. -/
def Interpretation.Equivalent {P Q : Presentation k} (i j : Interpretation P Q) : Prop :=
  Nonempty (ComparisonWitness i j)

/-- The comparison of a program with itself uses reflexive primitive derivations. -/
private theorem tensorInterpretationEquivalentRefl {P Q : Presentation k}
    (i : Interpretation P Q) : i.Equivalent i :=
  ⟨⟨rfl, fun f => tensorDerivesRefl (i.total f),
    fun q => tensorDerivesRefl (i.quantity q)⟩⟩

/-- Reversing a comparison reverses each chosen primitive derivation. -/
private theorem tensorInterpretationEquivalentSymm {P Q : Presentation k}
    {i j : Interpretation P Q} (h : i.Equivalent j) : j.Equivalent i := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  dsimp only at hs
  cases hs
  exact ⟨⟨rfl, fun f => tensorDerivesSymm (ht f),
    fun q => tensorDerivesSymm (hq q)⟩⟩

/-- Composing comparisons composes their chosen primitive derivations. -/
private theorem tensorInterpretationEquivalentTrans {P Q : Presentation k}
    {i j z : Interpretation P Q} (h : i.Equivalent j) (g : j.Equivalent z) :
    i.Equivalent z := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases g with ⟨⟨gs, gt, gq⟩⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  rcases z with ⟨⟨sz, tz, qz⟩, lz⟩
  dsimp only at hs gs
  cases hs
  cases gs
  exact ⟨⟨rfl, fun f => tensorDerivesTrans (ht f) (gt f),
    fun q => tensorDerivesTrans (hq q) (gq q)⟩⟩

/-- Transport an equality of terms to a reflexive derivation of the same written equation. -/
private def tensorDerivesOfEq {P : Presentation k} {X Y}
    {e f : TensorExpression k P.signature X Y} (h : e = f) : Derives P e f := by
  subst f
  exact tensorDerivesRefl e

/-- Apply an interpretation to both sides and every node of a selected derivation. -/
private def tensorDerivesSubstitute {P Q : Presentation k} (i : Interpretation P Q)
    {X Y} {e f : TensorExpression k P.signature X Y} (d : Derives P e f) :
    Derives Q (i.toSubstitution.expression e) (i.toSubstitution.expression f) :=
  ⟨d.val.translate (fun l => (i.lawProof l).val) i.toSubstitution.equation,
    valid_substitution i.toSubstitution (fun l => (i.lawProof l).val)
      (fun l => (i.lawProof l).property) d.property⟩

/-- Primitive comparisons extend by the actual congruence inference rules to every
expression. Structural constructors have identical syntax once the sort maps agree. -/
private def tensorExpressionComparison {P Q : Presentation k}
    {i j : Interpretation P Q} (h : ComparisonWitness i j)
    {X Y} (e : TensorExpression k P.signature X Y) :
    Derives Q (h.sorts ▸ i.toSubstitution.expression e) (j.toSubstitution.expression e) := by
  rcases h with ⟨hs, ht, hq⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  dsimp only at hs
  cases hs
  induction e with
  | id X => exact tensorDerivesRefl _
  | zero X Y => exact tensorDerivesRefl _
  | total f => exact ht f
  | quantity q => exact hq q
  | swap X Y => exact tensorDerivesRefl _
  | assoc X Y Z => exact tensorDerivesRefl _
  | assocInv X Y Z => exact tensorDerivesRefl _
  | leftUnit X => exact tensorDerivesRefl _
  | leftUnitInv X => exact tensorDerivesRefl _
  | rightUnit X => exact tensorDerivesRefl _
  | rightUnitInv X => exact tensorDerivesRefl _
  | emptyArguments => exact tensorDerivesRefl _
  | emptyArgumentsInv => exact tensorDerivesRefl _
  | singleArgument s => exact tensorDerivesRefl _
  | singleArgumentInv s => exact tensorDerivesRefl _
  | permuteArguments e sorts => exact tensorDerivesRefl _
  | combineArguments e sorts => exact tensorDerivesRefl _
  | splitArguments e sorts => exact tensorDerivesRefl _
  | comp a b iha ihb => exact ⟨.binary .comp (equation _ _) iha.val ihb.val,
      .comp iha.property ihb.property⟩
  | tensor a b iha ihb => exact ⟨.binary .tensor (equation _ _) iha.val ihb.val,
      .tensor iha.property ihb.property⟩
  | add a b iha ihb => exact ⟨.binary .add (equation _ _) iha.val ihb.val,
      .add iha.property ihb.property⟩
  | smul a b ih => exact ⟨.unary .smul (equation _ _) ih.val, .smul a ih.property⟩

/-- Transport a selected derivation along explicit shape and term equalities. -/
private def tensorDerivesTransport {P : Presentation k} {X Y X' Y'}
    {e f : TensorExpression k P.signature X Y} {e' f' : TensorExpression k P.signature X' Y'}
    (hX : X = X') (hY : Y = Y') (he : HEq e e') (hf : HEq f f')
    (d : Derives P e f) : Derives P e' f' := by
  cases hX; cases hY; cases he; cases hf
  exact d

omit [CommRing k] in
/-- Expression translation respects retyping of the input expression. -/
theorem substitution_expression_heq (i : Substitution k S T)
    {X Y X' Y'} {e : TensorExpression k S X Y} {e' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (he : HEq e e') :
    HEq (i.expression e) (i.expression e') := by
  cases hX; cases hY; cases he; rfl

omit [CommRing k] in
/-- A composite primitive is the translated inner program with only its shape transport. -/
theorem substitution_comp_total_heq (i : Substitution k S T) (j : Substitution k T W)
    (f : S.Total) : HEq ((j.comp i).total f) (j.expression (i.total f)) := by
  simp only [Substitution.comp, eq_mp_eq_cast, cast_heq_iff_heq]
  rfl

omit [CommRing k] in
/-- The quantity program of a composite is the translated inner program up to shape transport. -/
theorem substitution_comp_quantity_heq (i : Substitution k S T) (j : Substitution k T W)
    (q : S.Quantity) : HEq ((j.comp i).quantity q) (j.expression (i.quantity q)) := by
  simp only [Substitution.comp, eq_mp_eq_cast, cast_heq_iff_heq]
  rfl

/-- Preserve derivable comparison when an inner interpretation is replaced by an
equivalent one. Substitution of its comparison trees makes composition descend to quotient theory arrows. -/
private theorem tensorInterpretationCompCongrInner {P Q V : Presentation k}
    (j : Interpretation Q V) {i i' : Interpretation P Q} (h : i.Equivalent i') :
    (j.comp i).Equivalent (j.comp i') := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases i' with ⟨⟨si', ti', qi'⟩, li'⟩
  dsimp only at hs
  cases hs
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_total_heq _ _ f).symm (substitution_comp_total_heq _ _ f).symm
      (tensorDerivesSubstitute j (ht f))
  · intro q
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_quantity_heq _ _ q).symm (substitution_comp_quantity_heq _ _ q).symm
      (tensorDerivesSubstitute j (hq q))

/-- Preserve derivable comparison when the outer interpretation changes within its
class. Comparing every inner replacement expression supplies the congruence needed for quotient composition. -/
private theorem tensorInterpretationCompCongrOuter {P Q V : Presentation k}
    {j j' : Interpretation Q V} (h : j.Equivalent j') (i : Interpretation P Q) :
    (j.comp i).Equivalent (j'.comp i) := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  rcases j' with ⟨⟨sj', tj', qj'⟩, lj'⟩
  dsimp only at hs
  cases hs
  have hw : ComparisonWitness
      ({ toSubstitution := ⟨sj, tj, qj⟩, lawProof := lj } : Interpretation Q V)
      ({ toSubstitution := ⟨sj, tj', qj'⟩, lawProof := lj' } : Interpretation Q V) := ⟨rfl, ht, hq⟩
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_total_heq _ _ f).symm (substitution_comp_total_heq _ _ f).symm
      (tensorExpressionComparison hw (i.total f))
  · intro q
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_quantity_heq _ _ q).symm (substitution_comp_quantity_heq _ _ q).symm
      (tensorExpressionComparison hw (i.quantity q))

/-- Combine the inner and outer congruence arguments so composition of tensor
interpretations is well defined on their derivable-comparison quotient. -/
private theorem tensorInterpretationCompCongr {P Q V : Presentation k}
    {i i' : Interpretation P Q} {j j' : Interpretation Q V}
    (h : i.Equivalent i') (g : j.Equivalent j') : (j.comp i).Equivalent (j'.comp i') :=
  tensorInterpretationEquivalentTrans (tensorInterpretationCompCongrInner j h)
    (tensorInterpretationCompCongrOuter g i')

/-- Compare composition with the source identity to the original interpretation.
Transporting the renamed primitive programs supplies the left unit law of the quotient theory category. -/
private theorem tensorInterpretationCompId {P Q : Presentation k} (i : Interpretation P Q) :
    (i.comp (Interpretation.identity P)).Equivalent i := by
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    have he : HEq ((Interpretation.identity P).total f) (TensorExpression.total f : TensorExpression k P.signature _ _) := by
      simp only [Interpretation.identity, Substitution.ofNames, TensorExpression.rename,
        SignatureNames.identity, cast_heq_iff_heq]
      rfl
    have h := substitution_expression_heq i.toSubstitution
      (congrArg TensorShape.arguments (List.map_id (P.signature.totalArity f).inputs)) rfl he
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_total_heq _ _ f).trans h))
  · intro q
    have he : HEq ((Interpretation.identity P).quantity q) (TensorExpression.quantity q : TensorExpression k P.signature _ _) := by
      simp only [Interpretation.identity, Substitution.ofNames, TensorExpression.rename,
        SignatureNames.identity, cast_heq_iff_heq]
      rfl
    have h := substitution_expression_heq i.toSubstitution
      (congrArg TensorShape.arguments (List.map_id (P.signature.quantityArity q).inputs)) rfl he
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_quantity_heq _ _ q).trans h))

/-- Compare composition with the target identity to the original interpretation.
Expression-level identity substitution supplies the right unit law of the quotient theory category. -/
private theorem tensorInterpretationIdComp {P Q : Presentation k} (i : Interpretation P Q) :
    ((Interpretation.identity Q).comp i).Equivalent i := by
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_total_heq _ _ f).trans
      (substitution_expression_identity (i.total f))))
  · intro q
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_quantity_heq _ _ q).trans
      (substitution_expression_identity (i.quantity q))))

/-- Compare the two bracketings of three interpretations through expression
substitution coherence. The resulting derivations establish associativity in the quotient theory category. -/
private theorem tensorInterpretationCompAssoc {P Q V Z : Presentation k}
    (i : Interpretation P Q) (j : Interpretation Q V) (z : Interpretation V Z) :
    (z.comp (j.comp i)).Equivalent ((z.comp j).comp i) := by
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    have h := substitution_expression_heq z.toSubstitution
      (tensorShape_rename_comp (.arguments (P.signature.totalArity f).inputs) i.onSort j.onSort).symm
      rfl (substitution_comp_total_heq i.toSubstitution j.toSubstitution f)
    exact tensorDerivesOfEq (eq_of_heq
      ((substitution_comp_total_heq _ _ f).trans (h.trans
        ((substitution_expression_comp j.toSubstitution z.toSubstitution (i.total f)).trans
          (substitution_comp_total_heq _ _ f).symm))))
  · intro q
    have h := substitution_expression_heq z.toSubstitution
      (tensorShape_rename_comp (.arguments (P.signature.quantityArity q).inputs) i.onSort j.onSort).symm
      rfl (substitution_comp_quantity_heq i.toSubstitution j.toSubstitution q)
    exact tensorDerivesOfEq (eq_of_heq
      ((substitution_comp_quantity_heq _ _ q).trans (h.trans
        ((substitution_expression_comp j.toSubstitution z.toSubstitution (i.quantity q)).trans
          (substitution_comp_quantity_heq _ _ q).symm))))

/-- The setoid of interpretations modulo derivable comparison of their primitive programs. -/
def interpretationSetoid (P Q : Presentation k) : Setoid (Interpretation P Q) where
  r := Interpretation.Equivalent
  iseqv := ⟨tensorInterpretationEquivalentRefl, tensorInterpretationEquivalentSymm,
    tensorInterpretationEquivalentTrans⟩

/-- The small category of tensor presentations and derivably equal typed programs. -/
instance : Category (Presentation k) where
  Hom P Q := Quotient (interpretationSetoid P Q)
  id P := Quotient.mk _ (Interpretation.identity P)
  comp i j := Quotient.map₂ (fun i j => Interpretation.comp j i)
    (fun _ _ h _ _ g => tensorInterpretationCompCongr h g) i j
  id_comp i := Quotient.inductionOn i fun a => Quotient.sound (tensorInterpretationCompId a)
  comp_id i := Quotient.inductionOn i fun a => Quotient.sound (tensorInterpretationIdComp a)
  assoc i j z := Quotient.inductionOn₃ i j z fun a b c =>
    Quotient.sound (tensorInterpretationCompAssoc a b c)

/-- The arrow of tensor presentations represented by a permitted interpretation. -/
def Interpretation.arrow {P Q : Presentation k} (i : Interpretation P Q) : P ⟶ Q :=
  Quotient.mk _ i

/-- Detect equality of functors into a full Law subcategory after forgetting its
property witnesses. This reduces comparisons of model pullbacks to comparisons of their tensor structures. -/
private theorem full_functor_ext {X Y : Type*} [Category* X] [Category* Y] (P : ObjectProperty Y)
    {F G : X ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have lift_eq {H K : X ⥤ Y} (hHK : H = K) (hh : ∀ X, P (H.obj X)) (hk : ∀ X, P (K.obj X)) :
      P.lift H hh = P.lift K hk := by subst K; rfl
  exact lift_eq h (fun x => (F.obj x).property) (fun x => (G.obj x).property)

/-- Compare reindexed structure functors using abstract object equalities and
the common sort map. Keeping this extensionality step abstract prevents the
kernel from expanding model Law proofs while comparing dependent morphisms. -/
private theorem pullback_comp_eq_of_obj_eq {C : Type*} [Category* C]
    (F : C ⥤ TensorStructure R T) (i j : Substitution R S T)
    (hs : i.onSort = j.onSort)
    (ho : ∀ A, structurePullback i (F.obj A) = structurePullback j (F.obj A)) :
    F ⋙ pullback i = F ⋙ pullback j := by
  cases i with
  | mk f t q =>
    cases j with
    | mk g t' q' =>
      change f = g at hs
      subst g
      exact Functor.hext ho (fun A B h => hom_heq (ho A) (ho B) HEq.rfl)

/-- Derivable primitive comparisons identify each underlying reduct structure.
This object calculation is independent of the functor extensionality proof. -/
private theorem modelPullback_structure_eq {P Q : Presentation k}
    (i j : Interpretation P Q) (h : i.Equivalent j)
    (R : Type u) [CommRing R] [Algebra k R] (M : Models Q R) :
    structurePullback (i.toSubstitution.mapScalars (algebraMap k R)) M.obj =
      structurePullback (j.toSubstitution.mapScalars (algebraMap k R)) M.obj := by
  obtain ⟨⟨f, t, q⟩, pi⟩ := i
  obtain ⟨⟨g, t', q'⟩, pj⟩ := j
  obtain ⟨⟨sorts, totals, quantities⟩⟩ := h
  change f = g at sorts
  subst g
  refine structure_ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext n
    apply MultilinearMap.ext
    intro x
    exact LinearMap.congr_fun ((totals n).property.sound R M) _
  · apply heq_of_eq
    funext n
    apply MultilinearMap.ext
    intro x
    exact LinearMap.congr_fun ((quantities n).property.sound R M) _

/-- Equivalent tensor interpretations induce equal functors on models. -/
theorem modelPullback_eq {P Q : Presentation k} (i j : Interpretation P Q) (h : i.Equivalent j)
    (R : Type u) [CommRing R] [Algebra k R] : modelPullback i R = modelPullback j R := by
  obtain ⟨w⟩ := h
  apply full_functor_ext
  exact pullback_comp_eq_of_obj_eq (modelsProperty Q R).ι
    (i.toSubstitution.mapScalars (algebraMap k R))
    (j.toSubstitution.mapScalars (algebraMap k R)) w.sorts
    (fun M => modelPullback_structure_eq i j ⟨w⟩ R M)


/-- Scalar extension on the full Law subcategory uses Proposition 4.10. -/
def coefficientChange (P : Presentation k) {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    Models P A ⥤ Models P B := by
  letI := f.hom.toRingHom.toAlgebra
  exact (modelsProperty P B).lift ((modelsProperty P A).ι ⋙ extendStructureFunctor A B P.signature)
    (by
      intro M l
      have h := tensorLaw_holds_baseChange (R := B) (M.property l)
      have c : (algebraMap A B).comp (algebraMap k A) = algebraMap k B :=
        RingHom.ext (fun x => f.hom.commutes x)
      rw [RealizationFamilies.tensorLaw_mapScalars_comp, c] at h
      exact h)


omit [CommRing k] in
/-- A substitution is determined by its sort map and its total and quantity programs. -/
theorem subst_ext {i j : Substitution k S T} (h : i.onSort = j.onSort)
    (hf : HEq i.total j.total) (hq : HEq i.quantity j.quantity) : i = j := by
  cases i
  cases j
  cases h
  cases hf
  cases hq
  rfl

/-- Changing scalars commutes with the substitution induced by a map of signature names. -/
theorem mapScalars_names (n : SignatureNames S T) (b : k →+* R) :
    (Substitution.ofNames n).mapScalars b = Substitution.ofNames n := by
  refine subst_ext ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (funext fun f => (TensorExpression.rename_mapScalars n b (.total f)).symm)
  · exact heq_of_eq (funext fun q => (TensorExpression.rename_mapScalars n b (.quantity q)).symm)

/-- Changing scalars preserves composition of typed substitutions. -/
theorem mapScalars_comp_subst (i : Substitution k S T) (j : Substitution k T W) (b : k →+* R) :
    (j.comp i).mapScalars b = (j.mapScalars b).comp (i.mapScalars b) := by
  have mapped {Γ Δ : List W.SortType} (h : Γ = Δ) {s}
      {e : TensorExpression k W (.arguments Γ) (.sort s)}
      {e' : TensorExpression k W (.arguments Δ) (.sort s)} (he : HEq e e') :
      HEq (e.mapScalars b) (e'.mapScalars b) := by
    subst Δ
    cases he
    rfl
  have atPrimitive (a : Arity S.SortType) (e : TensorExpression k T (.arguments (a.inputs.map i.onSort)) (.sort (i.onSort a.output))) :=
    (mapped List.map_map (expression_comp_program j a e)).symm.trans
      ((heq_of_eq (expression_mapScalars j b e).symm).trans
        (expression_comp_program (j.mapScalars b) a (e.mapScalars b)))
  refine subst_ext ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (funext fun f => eq_of_heq (atPrimitive _ (i.total f)))
  · exact heq_of_eq (funext fun q => eq_of_heq (atPrimitive _ (i.quantity q)))

/-- Two successive scalar changes act on a substitution by the composite ring homomorphism. -/
theorem mapScalars_tower {R' : Type u} [CommRing R'] (i : Substitution k S T)
    (b : k →+* R) (c : R →+* R') :
    (i.mapScalars b).mapScalars c = i.mapScalars (c.comp b) := by
  refine subst_ext ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (funext fun f => RealizationFamilies.tensorExpression_mapScalars_comp b c (i.total f))
  · exact heq_of_eq (funext fun q => RealizationFamilies.tensorExpression_mapScalars_comp b c (i.quantity q))

/-- The identity tensor interpretation induces the identity functor on models. -/
theorem modelPullback_identity (P : Presentation k) (A : CommAlgCat.{u} k) :
    modelPullback (Interpretation.identity P) A = 𝟭 _ := by
  apply full_functor_ext
  change (modelsProperty P A).ι ⋙ pullback ((Substitution.ofNames _).mapScalars _) = _
  rw [mapScalars_names, pullback_id]
  rfl


/-- Tensor model pullback takes composition of interpretations to composition in reverse order. -/
theorem modelPullback_comp {P Q W : Presentation k} (i : Interpretation P Q) (j : Interpretation Q W)
    (A : CommAlgCat.{u} k) : modelPullback j A ⋙ modelPullback i A = modelPullback (j.comp i) A := by
  apply full_functor_ext
  change (modelsProperty W A).ι ⋙ (pullback (j.toSubstitution.mapScalars _) ⋙
    pullback (i.toSubstitution.mapScalars _)) =
      (modelsProperty W A).ι ⋙ pullback ((j.toSubstitution.comp i.toSubstitution).mapScalars _)
  rw [pullback_comp, mapScalars_comp_subst]


/-- Scalar extension of tensor models commutes with pullback along a permitted interpretation. -/
theorem model_coefficient_square {P Q : Presentation k} (i : Interpretation P Q)
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) : modelPullback i A ⋙ coefficientChange P f =
      coefficientChange Q f ⋙ modelPullback i B := by
  letI := f.hom.toRingHom.toAlgebra
  have c : (algebraMap A B).comp (algebraMap k A) = algebraMap k B :=
    RingHom.ext (fun x => f.hom.commutes x)
  apply full_functor_ext
  change (modelsProperty Q A).ι ⋙ (pullback (i.toSubstitution.mapScalars _) ⋙ extendStructureFunctor A B _) =
    (modelsProperty Q A).ι ⋙ (extendStructureFunctor A B _ ⋙ pullback (i.toSubstitution.mapScalars _))
  rw [coefficient_square, mapScalars_tower, c]


/-- The actual scalar unit at every sort, as an isomorphism of Law models. -/
def modelScalarUnit (P : Presentation k) (A : CommAlgCat.{u} k) :
    coefficientChange P (𝟙 A) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => (modelsProperty P A).isoMk (structureScalarUnit M.obj)) (by
    intro M N h
    exact ObjectProperty.hom_ext _ ((scalarUnitNatIso A P.signature).hom.naturality h.hom))

/-- The actual two-step scalar comparison at every sort, as an isomorphism of Law models. -/
def modelScalarTower (P : Presentation k) {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) :
    coefficientChange P f ⋙ coefficientChange P g ≅ coefficientChange P (f ≫ g) := by
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := (f ≫ g).hom.toRingHom.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact NatIso.ofComponents (fun M => (modelsProperty P C).isoMk
    (structureScalarTower (R := B) (S := C) M.obj)) (by
      intro M N h
      exact ObjectProperty.hom_ext _
        ((scalarTowerNatIso (k := A) (R := B) (S := C) P.signature).hom.naturality h.hom))

/-- The two tower comparisons for three algebra maps agree. -/
private theorem modelScalar_assoc (P : Presentation k) {R S T U : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) :
    Functor.whiskerRight (modelScalarTower P f g).hom (coefficientChange P h) ≫
        (modelScalarTower P (f ≫ g) h).hom =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (coefficientChange P f) (modelScalarTower P g h).hom ≫
          (modelScalarTower P f (g ≫ h)).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  letI : Algebra S T := g.hom.toRingHom.toAlgebra
  letI : Algebra T U := h.hom.toRingHom.toAlgebra
  letI : Algebra R T := (g.hom.toRingHom.comp f.hom.toRingHom).toAlgebra
  letI : Algebra S U := (h.hom.toRingHom.comp g.hom.toRingHom).toAlgebra
  letI : Algebra R U := (h.hom.toRingHom.comp (g.hom.toRingHom.comp f.hom.toRingHom)).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  exact structureScalarTower_three (k := R) (R := S) (S := T) (T := U) A.obj

/-- The first identity algebra map gives the scalar unit comparison. -/
private theorem modelScalar_id_comp (P : Presentation k) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (modelScalarTower P (𝟙 R) f).hom =
      Functor.whiskerRight (modelScalarUnit P R).hom (coefficientChange P f) ≫
        (Functor.leftUnitor _).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  exact structureScalarTower_leftUnit (k := R) (R := S) A.obj

/-- The second identity algebra map gives the scalar unit comparison. -/
private theorem modelScalar_comp_id (P : Presentation k) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (modelScalarTower P f (𝟙 S)).hom =
      Functor.whiskerLeft (coefficientChange P f) (modelScalarUnit P S).hom ≫
        (Functor.rightUnitor _).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  exact structureScalarTower_rightUnit (k := R) (R := S) A.obj

/-- The coefficient pseudofunctor on all models of a fixed presentation. -/
private def modelCoefficients (P : Presentation k) :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun R => Cat.of (Models P R))
    (fun f => (coefficientChange P f).toCatHom)
    (fun R => Cat.Hom.isoMk (modelScalarUnit P R))
    (fun f g => Cat.Hom.isoMk (modelScalarTower P f g).symm) ?_ ?_ ?_
  · intro R S T U f g h
    ext1
    let e₁ := modelScalarTower P (f ≫ g) h
    let e₂ := Functor.isoWhiskerRight (modelScalarTower P f g) (coefficientChange P h)
    let e₃ := Functor.isoWhiskerLeft (coefficientChange P f) (modelScalarTower P g h)
    let e₄ := modelScalarTower P f (g ≫ h)
    change e₁.inv ≫ e₂.inv ≫ (Functor.associator _ _ _).hom ≫ e₃.hom ≫ e₄.hom = _
    have coherence : e₂.hom ≫ e₁.hom = (Functor.associator _ _ _).hom ≫ e₃.hom ≫ e₄.hom :=
      modelScalar_assoc P f g h
    have rearranged : e₃.hom ≫ e₄.hom =
        (Functor.associator _ _ _).inv ≫ e₂.hom ≫ e₁.hom := by
      rw [coherence]
      simp
    simp [rearranged]
  · intro R S f
    ext1
    let e₁ := modelScalarTower P (𝟙 R) f
    let e₂ := Functor.isoWhiskerRight (modelScalarUnit P R) (coefficientChange P f)
    let e₃ := (coefficientChange P f).leftUnitor
    change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
    have coherence : e₁.hom = e₂.hom ≫ e₃.hom := modelScalar_id_comp P f
    simp [← coherence]
  · intro R S f
    ext1
    let e₁ := modelScalarTower P f (𝟙 S)
    let e₂ := Functor.isoWhiskerLeft (coefficientChange P f) (modelScalarUnit P S)
    let e₃ := (coefficientChange P f).rightUnitor
    change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
    have coherence : e₁.hom = e₂.hom ≫ e₃.hom := modelScalar_comp_id P f
    simp [← coherence]

/-- Descend tensor model pullback to derivable-comparison classes of interpretations.
Equality of pullback functors for equivalent representatives makes the theory action well defined. -/
private def quotientModelPullback {P Q : Presentation k} (i : P ⟶ Q) (R : CommAlgCat.{u} k) :
    Models Q R ⥤ Models P R :=
  Quotient.liftOn i (fun j => modelPullback j R) (fun x y h => modelPullback_eq x y h R)

/-- Collect tensor model pullbacks and scalar-extension pseudofunctors into rows for
Setting 7.1, using the model coefficient square to supply interchange at each theory arrow. -/
def tensorRows (k : Type u) [CommRing k] :
    TheoryRows (CommAlgCat.{u} k) (Presentation k)ᵒᵖ where
  coeff P := modelCoefficients P.unop
  pull R {X Y} i := (quotientModelPullback i.unop R).toCatHom
  pull_id R P := Cat.ext (modelPullback_identity P.unop R)
  pull_comp R {X Y Z} f g := by
    apply Cat.ext
    exact Quotient.inductionOn₂ (motive := fun a b => quotientModelPullback (a ≫ b) R =
      quotientModelPullback b R ⋙ quotientModelPullback a R) g.unop f.unop
      (fun i j => (modelPullback_comp i j R).symm)
  square {R S} f {X Y} i := by
    apply Cat.ext
    exact Quotient.inductionOn i.unop (fun j => model_coefficient_square j f)

/-- Evaluation at a sort detects equality transport as identity whenever the
two model structures have the same underlying module at that sort. -/
private def sortEvaluation (P : Presentation k) (R : CommAlgCat.{u} k) (s : P.signature.SortType) :
    Models P R ⥤ ModuleCat.{u} R where
  obj M := M.obj.carrier s
  map h := ModuleCat.ofHom (h.hom.onSort s)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Use evaluation at all sorts as a jointly faithful family on tensor model maps.
This reduces unit and compositor modification squares to the existing linear scalar comparisons. -/
private theorem sortEvaluation_ext {P : Presentation k} {R : CommAlgCat.{u} k}
    {M N : Models P R} {a b : M ⟶ N} (h : ∀ s, (sortEvaluation P R s).map a =
      (sortEvaluation P R s).map b) : a = b := by
  apply ObjectProperty.hom_ext
  apply TensorStructure.Hom.ext
  funext s
  exact congrArg ModuleCat.Hom.hom (h s)

/-- Read a reduct's action on a model map at one source sort as the original map
at its translated sort. This identifies the two sides of the scalar coherence tests. -/
private theorem pullSortMap {P Q : Presentation k} (i : Interpretation P Q) (R : CommAlgCat.{u} k)
    {M N : Models Q R} (h : M ⟶ N) (s : P.signature.SortType) :
    (sortEvaluation P R s).map ((modelPullback i R).map h) =
      (sortEvaluation Q R (i.onSort s)).map h := rfl

/-- Read the model scalar-unit component at one sort as the original module
scalar-unit map, so theory naturality can be checked without unfolding Law witnesses. -/
private theorem unitSortMap (P : Presentation k) (R : CommAlgCat.{u} k)
    (M : Models P R) (s : P.signature.SortType) :
    (sortEvaluation P R s).map ((modelScalarUnit P R).hom.app M) =
      ModuleCat.ofHom (scalarUnit (k := R) (M := M.obj.carrier s)).toLinearMap := rfl

/-- Read the inverse model scalar-tower component at one sort as the module tower
inverse. The displayed algebra instances fix the scalar tower used in the compositor naturality test. -/
private theorem towerInvSortMap (P : Presentation k) {R S U : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : S ⟶ U) (M : Models P R) (s : P.signature.SortType) :
    letI : Algebra R S := f.hom.toRingHom.toAlgebra
    letI : Algebra S U := g.hom.toRingHom.toAlgebra
    letI : Algebra R U := (f ≫ g).hom.toRingHom.toAlgebra
    letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq fun _ => rfl
    (sortEvaluation P U s).map ((modelScalarTower P f g).inv.app M) =
      ModuleCat.ofHom (scalarTower (k := R) (R := S) (S := U) (M := M.obj.carrier s)).symm.toLinearMap := rfl

/-- Check coefficient-unit naturality for a written tensor interpretation by
jointly faithful sort evaluations. Both paths become the same original module scalar-unit map. -/
private theorem tensorUnitAtRepresentative {P Q : Presentation k} (i : Interpretation P Q)
    (R : CommAlgCat.{u} k) : (tensorRows k).UnitAt R i.arrow.op := by
  refine TheoryRows.rectangle_by_tests (p := (modelPullback i R).toCatHom)
    (q := (modelPullback i R).toCatHom) (modelScalarUnit Q R).hom.toCatHom₂
    (modelScalarUnit P R).hom.toCatHom₂ ((tensorRows k).square (𝟙 R) i.arrow.op)
    (show (modelPullback i R).toCatHom ≫ 𝟙 _ = 𝟙 _ ≫ (modelPullback i R).toCatHom by simp)
    (sortEvaluation P R) (sortEvaluation_ext (P := P) (R := R)) ?_
  intro M s
  exact (heq_of_eq (unitSortMap P R ((modelPullback i R).obj M) s)).trans
    (heq_of_eq ((pullSortMap i R ((modelScalarUnit Q R).hom.app M) s).trans
      (unitSortMap Q R M (i.onSort s)))).symm

/-- Extend the representative coefficient-unit square to every quotient theory
arrow. This supplies unit naturality for assembling the tensor coefficient-theory family. -/
theorem tensorUnitNatural (R : CommAlgCat.{u} k) : (tensorRows k).UnitNatural R := by
  intro X Y i
  exact Quotient.inductionOn (motive := fun a : Y.unop ⟶ X.unop => (tensorRows k).UnitAt R a.op)
    i.unop (fun j => tensorUnitAtRepresentative j R)

/-- Check coefficient-compositor naturality for a written interpretation by sort
evaluation. Each path is identified with the same inverse scalar-tower map on the translated carrier. -/
private theorem tensorCompAtRepresentative {P Q : Presentation k} (i : Interpretation P Q)
    {R S U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ U) :
    (tensorRows k).CompAt f g i.arrow.op := by
  refine TheoryRows.rectangle_by_tests (p := (modelPullback i R).toCatHom)
    (q := (modelPullback i U).toCatHom) (modelScalarTower Q f g).inv.toCatHom₂
    (modelScalarTower P f g).inv.toCatHom₂ ((tensorRows k).square (f ≫ g) i.arrow.op)
    ((tensorRows k).comp_square f g i.arrow.op) (sortEvaluation P U)
    (sortEvaluation_ext (P := P) (R := U)) ?_
  intro M s
  exact (heq_of_eq (towerInvSortMap P f g ((modelPullback i R).obj M) s)).trans
    (heq_of_eq ((pullSortMap i U ((modelScalarTower Q f g).inv.app M) s).trans
      (towerInvSortMap Q f g M (i.onSort s)))).symm

/-- Descend coefficient-compositor naturality from written interpretations to all
quotient theory arrows, supplying the composition modification required by Setting 7.1. -/
theorem tensorCompNatural {R S U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ U) :
    (tensorRows k).CompNatural f g := by
  intro X Y i
  exact Quotient.inductionOn (motive := fun a : Y.unop ⟶ X.unop => (tensorRows k).CompAt f g a.op)
    i.unop (fun j => tensorCompAtRepresentative j f g)

/-- The common family uses the evaluated maps and the original scalar unit and tower;
its coherence includes the three-stage pure-tensor computation. -/
theorem bundled (k : Type u) [CommRing k] :
    ∃ F : CoefficientTheoryFamily (CommAlgCat.{u} k) (Presentation k),
      (∀ A P, F.fiber A P = Cat.of (Models P A)) ∧
      (∀ A {P Q} (i : Interpretation P Q), HEq (F.theoryPullback A i.arrow) (modelPullback i A)) ∧
      (∀ {A B} (f : A ⟶ B) P, HEq (F.coefficientChange f P) (coefficientChange P f)) ∧
      (∀ A P, HEq (F.theoryUnit A P) (eqToIso (modelPullback_identity P A).symm)) ∧
      (∀ A {P Q W} (i : Interpretation P Q) (j : Interpretation Q W),
        HEq (F.theoryComposition A i.arrow j.arrow) (eqToIso (modelPullback_comp i j A))) ∧
      (∀ A P, HEq (F.coefficientUnit A P) (modelScalarUnit P A)) ∧
      (∀ {A B C} (f : A ⟶ B) (g : B ⟶ C) P,
        HEq (F.coefficientComposition f g P) (modelScalarTower P f g)) ∧
      (∀ {A B} (f : A ⟶ B) {P Q} (i : Interpretation P Q),
        HEq (F.interchange f i.arrow) (eqToIso (model_coefficient_square i f))) := by
  refine ⟨(tensorRows k).assemble tensorUnitNatural tensorCompNatural, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro R T
    exact heq_of_eq ((tensorRows k).readUnit tensorUnitNatural tensorCompNatural R T)
  · intro R X Y Z i j
    exact heq_of_eq ((tensorRows k).readComp tensorUnitNatural tensorCompNatural R i.arrow j.arrow)
  · intro R P
    exact heq_of_eq ((tensorRows k).readCoeffUnit tensorUnitNatural tensorCompNatural R P)
  · intro R S U f g P
    exact heq_of_eq ((tensorRows k).readCoeffComp tensorUnitNatural tensorCompNatural f g P)
  · intro R S f X Y i
    exact heq_of_eq ((tensorRows k).readInterchange tensorUnitNatural tensorCompNatural f i.arrow)

end TensorTheory
end SHIGURE.SemanticChanges
