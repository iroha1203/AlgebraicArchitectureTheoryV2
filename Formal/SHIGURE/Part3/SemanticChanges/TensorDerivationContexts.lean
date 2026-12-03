import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheorySemantics

/-!
# Written tensor derivations in declaration contexts

Each node records its two typed programs. Restriction follows the original tree and
reindexes its named leaves, including leaves bearing equal equations under different
Law names. Unit and composition comparisons have their own selected trees.

The helpers below implement Section 7.1 restriction for these fixed selections. Support
closure retains every intermediate type and program, and the injective named inclusion
makes each supported lift unique. No equality modulo derivability is used to identify
written programs or ordered argument positions.

## Implementation notes

The syntactic injectivity argument uses a total retraction into expressions packed with
their boundaries. A genuine inverse is unavailable for target expressions outside the
subsignature image; default expressions make recursion total and disappear on renamed
inputs. The separate `unshape` retraction fixes boundary types for chosen supported term
lifts, avoiding repeated dependent casts when validity is restricted. Existence and
reembedding theorems justify these choices before they are used for selected proof trees.
-/

open CategoryTheory
universe u j h
open scoped Classical
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory
variable {k : Type u} [CommRing k]

/-- The names occurring in full-domain tensor equations. -/
inductive Declaration (P : Presentation k)
  | sort (s : P.signature.SortType)
  | total (f : P.signature.Total)
  | quantity (q : P.signature.Quantity)
  | law (l : P.LawName)

variable {P Q W : Presentation k}

/-- All typed sorts in the boundary of an expression. -/
def shapeSorts {S : Type u} : TensorShape S → Set S
  | .unit => ∅
  | .sort s => {s}
  | .arguments Γ => {s | s ∈ Γ}
  | .tensor X Y => shapeSorts X ∪ shapeSorts Y

/-- Include intermediate shapes, operation names and the entire written syntax on both
sides of a composition. Structural comparisons contain only sorts. -/
def expressionSupport (P : Presentation k) : {X Y : TensorShape P.signature.SortType} →
    TensorExpression k P.signature X Y → Set (Declaration P)
  | X, Y, e =>
    Declaration.sort '' (shapeSorts X ∪ shapeSorts Y) ∪
      match e with
      | .total f => {Declaration.total f}
      | .quantity q => {Declaration.quantity q}
      | .comp a b => expressionSupport P a ∪ expressionSupport P b
      | .tensor a b => expressionSupport P a ∪ expressionSupport P b
      | .add a b => expressionSupport P a ∪ expressionSupport P b
      | .smul _ a => expressionSupport P a
      | _ => ∅

/-- The declaration support of a written equation in Section 7.1 includes both programs, so
closure retains their intermediate syntax as well as their boundaries. Named Law leaves
are recorded separately by `ProofTree.support`. -/
def lawSupport (P : Presentation k) (l : TensorLaw k P.signature) : Set (Declaration P) :=
  expressionSupport P l.left ∪ expressionSupport P l.right

/-- Supports read every intermediate equation, including all the named leaves. -/
def ProofTree.support : ProofTree P → Set (Declaration P)
  | .required l => {Declaration.law l} ∪ lawSupport P (P.law l)
  | .leaf _ e => lawSupport P e
  | .unary _ e d => lawSupport P e ∪ d.support
  | .binary _ e d h => lawSupport P e ∪ d.support ∪ h.support

omit [CommRing k] in
/-- Expression support contributes sorts and operation names, but cannot supply a named Law
dependency. This separation lets restriction recover the particular Law name selected at
a required leaf. -/
private theorem law_not_mem_expression {X Y : TensorShape P.signature.SortType}
    (e : TensorExpression k P.signature X Y) (l : P.LawName) :
    Declaration.law l ∉ expressionSupport P e := by
  induction e <;> simp_all [expressionSupport]

omit [CommRing k] in
/-- The two programs of an equation introduce no Law names into its support. This helper
prevents equal written equations from obscuring which named premise a selected tree
actually uses. -/
private theorem law_not_mem_lawSupport (e : TensorLaw k P.signature) (l : P.LawName) :
    Declaration.law l ∉ lawSupport P e := by
  exact fun h => h.elim (law_not_mem_expression e.left l) (law_not_mem_expression e.right l)

omit [CommRing k] in
/-- The tree records exactly the name actually selected, even for duplicate equations. -/
theorem required_law_mem_iff (l l' : P.LawName) :
    Declaration.law l' ∈ (ProofTree.required l : ProofTree P).support ↔ l' = l := by
  simp only [ProofTree.support, Set.mem_union, Set.mem_singleton_iff,
    Declaration.law.injEq, law_not_mem_lawSupport, or_false]

/-- A closed named subpresentation is presented by its actual embedding; retained
Law names refer to the original written equations after typed reindexing. -/
structure Context (P : Presentation k) where
  selected : Presentation k
  names : Subsignature selected.signature P.signature
  lawName : selected.LawName → P.LawName
  injectiveLaw : Function.Injective lawName
  law_eq : ∀ l, (selected.law l).rename names.val = P.law (lawName l)

/-- Read membership directly from the image of the named context. -/
def Context.kept (U : Context P) : Set (Declaration P)
  | .sort s => s ∈ Set.range U.names.val.onSort
  | .total f => f ∈ Set.range U.names.val.onTotal
  | .quantity q => q ∈ Set.range U.names.val.onQuantity
  | .law l => l ∈ Set.range U.lawName

/-- An injective sort map reflects equality of ordered argument lists. Context lifting uses
this to align arities without identifying repeated positions or changing their order. -/
private theorem list_map_injective {A B : Type u} {f : A → B}
    (hf : Function.Injective f) : Function.Injective (List.map f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          exact congrArg₂ List.cons (hf h.1) (ih h.2)

/-- A context's injective sort inclusion reflects complete tensor shapes, including ordered
argument lists and tensor brackets. This aligns independently lifted boundaries before
expressions are combined. -/
private theorem shape_rename_injective {A B : Type u} {f : A → B}
    (hf : Function.Injective f) : Function.Injective (TensorShape.rename f) := by
  intro X Y h
  induction X generalizing Y with
  | unit => cases Y <;> cases h; rfl
  | sort s =>
      cases Y with
      | sort t => exact congrArg TensorShape.sort (hf (TensorShape.sort.inj h))
      | unit => cases h
      | arguments Γ => cases h
      | tensor X Y => cases h
  | arguments Γ =>
      cases Y <;> try cases h
      exact congrArg TensorShape.arguments (list_map_injective hf (TensorShape.arguments.inj h))
  | tensor X Z ihX ihZ =>
      cases Y <;> try cases h
      exact congrArg₂ TensorShape.tensor (ihX (TensorShape.tensor.inj h).1)
        (ihZ (TensorShape.tensor.inj h).2)

/-- Lift each position of an ordered argument list when all its sorts lie in the image. No
injectivity is needed for existence, and repeated sorts retain their separate positions. -/
private theorem list_lift_exists {A B : Type u} (f : A → B) (Γ : List B)
    (h : ∀ s ∈ Γ, s ∈ Set.range f) : ∃ Δ : List A, Δ.map f = Γ := by
  induction Γ with
  | nil => exact ⟨[], rfl⟩
  | cons s Γ ih =>
      obtain ⟨a, ha⟩ := h s (by simp)
      obtain ⟨Δ, hΔ⟩ := ih (fun t ht => h t (by simp [ht]))
      exact ⟨a :: Δ, by simp only [List.map_cons, ha, hΔ]⟩

/-- Construct a preimage of a tensor shape from image membership of all its sorts. This
supplies the boundary data needed by support-based expression lifting, preserving the
written shape constructors. -/
private theorem shape_lift_exists {A B : Type u} (f : A → B) (X : TensorShape B)
    (h : shapeSorts X ⊆ Set.range f) : ∃ Y : TensorShape A, Y.rename f = X := by
  induction X with
  | unit => exact ⟨.unit, rfl⟩
  | sort s =>
      obtain ⟨a, ha⟩ := h (by exact Set.mem_singleton s)
      exact ⟨.sort a, congrArg TensorShape.sort ha⟩
  | arguments Γ =>
      obtain ⟨Δ, hΔ⟩ := list_lift_exists f Γ (fun _ hs => h hs)
      exact ⟨.arguments Δ, congrArg TensorShape.arguments hΔ⟩
  | tensor X Y ihX ihY =>
      obtain ⟨X', hX⟩ := ihX (fun _ hs => h (Or.inl hs))
      obtain ⟨Y', hY⟩ := ihY (fun _ hs => h (Or.inr hs))
      exact ⟨.tensor X' Y', congrArg₂ TensorShape.tensor hX hY⟩

omit [CommRing k] in
/-- Every boundary sort is visible in expression support, even when the expression has no
operation names. Thus context closure controls the types needed to reconstruct a
restricted program. -/
private theorem expression_boundary_support {X Y : TensorShape P.signature.SortType}
    (e : TensorExpression k P.signature X Y) :
    Declaration.sort '' (shapeSorts X ∪ shapeSorts Y) ⊆ expressionSupport P e := by
  cases e <;> exact Set.subset_union_left

omit [CommRing k] in
/-- Support containment provides preimages for both boundary shapes of a program. This is
the boundary step of Section 7.1 restriction, using the actual sort inclusion of the
selected context. -/
private theorem Context.shape_lift (U : Context P) {X Y : TensorShape P.signature.SortType}
    (e : TensorExpression k P.signature X Y) (h : expressionSupport P e ⊆ U.kept) :
    (∃ X' : TensorShape U.selected.signature.SortType, X'.rename U.names.val.onSort = X) ∧
    (∃ Y' : TensorShape U.selected.signature.SortType, Y'.rename U.names.val.onSort = Y) := by
  constructor
  · apply shape_lift_exists
    intro s hs
    exact h (expression_boundary_support e ⟨s, Or.inl hs, rfl⟩)
  · apply shape_lift_exists
    intro s hs
    exact h (expression_boundary_support e ⟨s, Or.inr hs, rfl⟩)

/-- Recover an ordered-argument permutation through an injective sort map while preserving
its sort compatibility. The recovered position bijection reembeds to the original one,
which is needed to preserve written wiring syntax. -/
private theorem position_equiv_lift {A B : Type u} (f : A → B) (hf : Function.Injective f)
    {Γ Δ : List A} (e : TensorPosition (Γ.map f) ≃ TensorPosition (Δ.map f))
    (sorts : ∀ i, i.1 = (e i).1) :
    ∃ e' : TensorPosition Γ ≃ TensorPosition Δ,
      (∀ i, i.1 = (e' i).1) ∧ renamePositionEquiv f e' = e := by
  let e' := (TensorPosition.mapEquiv f Γ).trans (e.trans (TensorPosition.mapEquiv f Δ).symm)
  refine ⟨e', ?_, ?_⟩
  · intro i
    apply hf
    calc
      f i.1 = (TensorPosition.mapEquiv f Γ i).1 := (TensorPosition.mapEquiv_fst f Γ i).symm
      _ = (e (TensorPosition.mapEquiv f Γ i)).1 := sorts _
      _ = (TensorPosition.mapEquiv f Δ (e' i)).1 := by simp only [e', Equiv.trans_apply,
          Equiv.apply_symm_apply]
      _ = f (e' i).1 := TensorPosition.mapEquiv_fst f Δ (e' i)
  · apply Equiv.ext
    intro i
    simp only [renamePositionEquiv, e', Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Lift a bijection from two argument blocks to one through an injective sort map. Both the
block distinction and individual positions survive, so combine and split constructors
retain their original wiring. -/
private theorem sum_position_equiv_lift {A B : Type u} (f : A → B) (hf : Function.Injective f)
    {Γ Δ Θ : List A}
    (e : TensorPosition (Γ.map f) ⊕ TensorPosition (Δ.map f) ≃ TensorPosition (Θ.map f))
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1) :
    ∃ e' : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ,
      (∀ i, Sum.elim Sigma.fst Sigma.fst i = (e' i).1) ∧ renameSumPositionEquiv f e' = e := by
  let m := Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ)
  let e' := m.trans (e.trans (TensorPosition.mapEquiv f Θ).symm)
  refine ⟨e', ?_, ?_⟩
  · intro i
    apply hf
    calc
      f (Sum.elim Sigma.fst Sigma.fst i) = Sum.elim Sigma.fst Sigma.fst (m i) := by
        cases i <;> exact (TensorPosition.mapEquiv_fst f _ _).symm
      _ = (e (m i)).1 := sorts _
      _ = (TensorPosition.mapEquiv f Θ (e' i)).1 := by simp only [e', Equiv.trans_apply,
          Equiv.apply_symm_apply]
      _ = f (e' i).1 := TensorPosition.mapEquiv_fst f Θ (e' i)
  · apply Equiv.ext
    intro i
    change TensorPosition.mapEquiv f Θ
      (e' ((Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ)).symm i)) = e i
    simp only [e', m, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Existence package for restricting one supported expression, keeping both lifted
boundaries and heterogeneous equality of the reembedded program. Varying boundaries are
retained explicitly rather than forcing casts before existence is proved. -/
private def ExpressionLift (U : Context P) {X Y : TensorShape P.signature.SortType}
    (e : TensorExpression k P.signature X Y) : Prop :=
  ∃ (X' Y' : TensorShape U.selected.signature.SortType) (a : TensorExpression k U.selected.signature X' Y'),
    X'.rename U.names.val.onSort = X ∧ Y'.rename U.names.val.onSort = Y ∧
      HEq (a.rename U.names.val) e

omit [CommRing k] in
/-- Transport heterogeneous equality through composition once its three boundary shapes
agree. Expression lifting uses this to reconstruct a composition node with its original
intermediate type. -/
private theorem lift_binary_heq {S : Signature.{u}} {X Y Z X' Y' Z' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {b : TensorExpression k S Y Z}
    {a' : TensorExpression k S X' Y'} {b' : TensorExpression k S Y' Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (ha : HEq a a') (hb : HEq b b') :
    HEq (TensorExpression.comp a b) (TensorExpression.comp a' b') := by
  cases hX; cases hY; cases hZ; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Transport two lifted programs through the tensor constructor after identifying all four
boundaries. This keeps the tensor branches and their order fixed during expression
reconstruction. -/
private theorem lift_tensor_heq {S : Signature.{u}}
    {X Y Z W X' Y' Z' W' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {b : TensorExpression k S Z W}
    {a' : TensorExpression k S X' Y'} {b' : TensorExpression k S Z' W'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hW : W = W')
    (ha : HEq a a') (hb : HEq b b') :
    HEq (TensorExpression.tensor a b) (TensorExpression.tensor a' b') := by
  cases hX; cases hY; cases hZ; cases hW; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Combine heterogeneous equalities of parallel programs into equality of their written
sum. The boundary identifications allow support-based lifting to preserve an addition
node exactly. -/
private theorem lift_add_heq {S : Signature.{u}} {X Y X' Y' : TensorShape S.SortType}
    {a b : TensorExpression k S X Y} {a' b' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') (hb : HEq b b') :
    HEq (TensorExpression.add a b) (TensorExpression.add a' b') := by
  cases hX; cases hY; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Carry a lifted program through scalar multiplication while retaining the same
coefficient. Only boundary and program equalities are needed for this syntactic
reconstruction step. -/
private theorem lift_smul_heq {S : Signature.{u}} {X Y X' Y' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {a' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') (r : k) :
    HEq (TensorExpression.smul r a) (TensorExpression.smul r a') := by
  cases hX; cases hY; cases ha; rfl

omit [CommRing k] in
/-- Lift an intermediate shape whose sorts occur in a supported expression. The occurrence
hypothesis connects that shape to context closure, rather than assuming its preimage
independently. -/
private theorem Context.lift_shape_in_expression (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e : TensorExpression k P.signature X Y)
    (h : expressionSupport P e ⊆ U.kept) (Z : TensorShape P.signature.SortType)
    (hz : ∀ s ∈ shapeSorts Z, Declaration.sort s ∈ expressionSupport P e) :
    ∃ Z' : TensorShape U.selected.signature.SortType, Z'.rename U.names.val.onSort = Z :=
  shape_lift_exists U.names.val.onSort Z (fun s hs => h (hz s hs))

omit [CommRing k] in
/-- Reconstruct a supported program constructor by constructor over the selected signature.
The support hypothesis supplies every name and intermediate shape; ordered-position
lifting preserves explicit permutation, combine, and split data. -/
private theorem expression_lift_exists (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e : TensorExpression k P.signature X Y)
    (h : expressionSupport P e ⊆ U.kept) : ExpressionLift U e := by
  induction e with
  | id X =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.id X) h X (by
        intro s hs
        simp [expressionSupport, hs])
      cases hX
      exact ⟨_, _, .id X', rfl, rfl, HEq.rfl⟩
  | zero X Y =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.zero X Y) h X (by
        intro s hs
        simp [expressionSupport, hs])
      obtain ⟨Y', hY⟩ := U.lift_shape_in_expression (.zero X Y) h Y (by
        intro s hs
        simp [expressionSupport, hs])
      cases hX
      cases hY
      exact ⟨_, _, .zero X' Y', rfl, rfl, HEq.rfl⟩
  | swap X Y =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.swap X Y) h X (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      obtain ⟨Y', hY⟩ := U.lift_shape_in_expression (.swap X Y) h Y (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      cases hX
      cases hY
      exact ⟨_, _, .swap X' Y', rfl, rfl, HEq.rfl⟩
  | assoc X Y Z =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.assoc X Y Z) h X (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      obtain ⟨Y', hY⟩ := U.lift_shape_in_expression (.assoc X Y Z) h Y (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      obtain ⟨Z', hZ⟩ := U.lift_shape_in_expression (.assoc X Y Z) h Z (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      cases hX
      cases hY
      cases hZ
      exact ⟨_, _, .assoc X' Y' Z', rfl, rfl, HEq.rfl⟩
  | assocInv X Y Z =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.assocInv X Y Z) h X (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      obtain ⟨Y', hY⟩ := U.lift_shape_in_expression (.assocInv X Y Z) h Y (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      obtain ⟨Z', hZ⟩ := U.lift_shape_in_expression (.assocInv X Y Z) h Z (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      cases hX
      cases hY
      cases hZ
      exact ⟨_, _, .assocInv X' Y' Z', rfl, rfl, HEq.rfl⟩
  | leftUnit X =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.leftUnit X) h X (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      cases hX
      exact ⟨_, _, .leftUnit X', rfl, rfl, HEq.rfl⟩
  | leftUnitInv X =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.leftUnitInv X) h X (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      cases hX
      exact ⟨_, _, .leftUnitInv X', rfl, rfl, HEq.rfl⟩
  | rightUnit X =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.rightUnit X) h X (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      cases hX
      exact ⟨_, _, .rightUnit X', rfl, rfl, HEq.rfl⟩
  | rightUnitInv X =>
      obtain ⟨X', hX⟩ := U.lift_shape_in_expression (.rightUnitInv X) h X (by
        intro s hs
        simp [expressionSupport, shapeSorts, hs])
      cases hX
      exact ⟨_, _, .rightUnitInv X', rfl, rfl, HEq.rfl⟩
  | emptyArguments => exact ⟨_, _, .emptyArguments, rfl, rfl, HEq.rfl⟩
  | emptyArgumentsInv => exact ⟨_, _, .emptyArgumentsInv, rfl, rfl, HEq.rfl⟩
  | singleArgument s =>
      obtain ⟨s', hs⟩ := @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts])
      cases hs
      exact ⟨_, _, .singleArgument s', rfl, rfl, HEq.rfl⟩
  | singleArgumentInv s =>
      obtain ⟨s', hs⟩ := @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts])
      cases hs
      exact ⟨_, _, .singleArgumentInv s', rfl, rfl, HEq.rfl⟩
  | total f =>
      obtain ⟨f', hf⟩ := @h (Declaration.total f) (by simp [expressionSupport])
      cases hf
      refine ⟨_, _, .total f', ?_, ?_, ?_⟩
      · exact congrArg (fun a : Arity P.signature.SortType => TensorShape.arguments a.inputs)
          (U.names.val.totalArity f')
      · exact congrArg (fun a : Arity P.signature.SortType => TensorShape.sort a.output)
          (U.names.val.totalArity f')
      · simp only [TensorExpression.rename, cast_heq_iff_heq]
        rfl
  | quantity q =>
      obtain ⟨q', hq⟩ := @h (Declaration.quantity q) (by simp [expressionSupport])
      cases hq
      refine ⟨_, _, .quantity q', ?_, ?_, ?_⟩
      · exact congrArg (fun a : Arity P.signature.SortType => TensorShape.arguments a.inputs)
          (U.names.val.quantityArity q')
      · exact congrArg (fun a : Arity P.signature.SortType => TensorShape.sort a.output)
          (U.names.val.quantityArity q')
      · simp only [TensorExpression.rename, cast_heq_iff_heq]
        rfl
  | @permuteArguments Γ Δ e sorts =>
      obtain ⟨Γ', hΓ⟩ := list_lift_exists U.names.val.onSort Γ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      obtain ⟨Δ', hΔ⟩ := list_lift_exists U.names.val.onSort Δ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      cases hΓ
      cases hΔ
      obtain ⟨e', hs, he⟩ := position_equiv_lift U.names.val.onSort U.names.property.1 e sorts
      refine ⟨_, _, .permuteArguments e' hs, rfl, rfl, ?_⟩
      simp only [TensorExpression.rename]
      cases he
      rfl
  | @combineArguments Γ Δ Θ e sorts =>
      obtain ⟨Γ', hΓ⟩ := list_lift_exists U.names.val.onSort Γ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      obtain ⟨Δ', hΔ⟩ := list_lift_exists U.names.val.onSort Δ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      obtain ⟨Θ', hΘ⟩ := list_lift_exists U.names.val.onSort Θ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      cases hΓ
      cases hΔ
      cases hΘ
      obtain ⟨e', hs, he⟩ := sum_position_equiv_lift U.names.val.onSort U.names.property.1 e sorts
      refine ⟨_, _, .combineArguments e' hs, rfl, rfl, ?_⟩
      simp only [TensorExpression.rename]
      cases he
      rfl
  | @splitArguments Γ Δ Θ e sorts =>
      obtain ⟨Γ', hΓ⟩ := list_lift_exists U.names.val.onSort Γ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      obtain ⟨Δ', hΔ⟩ := list_lift_exists U.names.val.onSort Δ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      obtain ⟨Θ', hΘ⟩ := list_lift_exists U.names.val.onSort Θ (by
        intro s hs
        exact @h (Declaration.sort s) (by simp [expressionSupport, shapeSorts, hs]))
      cases hΓ
      cases hΔ
      cases hΘ
      obtain ⟨e', hs, he⟩ := sum_position_equiv_lift U.names.val.onSort U.names.property.1 e sorts
      refine ⟨_, _, .splitArguments e' hs, rfl, rfl, ?_⟩
      simp only [TensorExpression.rename]
      cases he
      rfl
  | comp a b iha ihb =>
      obtain ⟨X', Y', a', hX, hY, ha⟩ := iha (fun _ hx => h (Or.inr (Or.inl hx)))
      obtain ⟨Y'', Z', b', hY', hZ, hb⟩ := ihb (fun _ hx => h (Or.inr (Or.inr hx)))
      have hYY : Y' = Y'' := shape_rename_injective U.names.property.1 (hY.trans hY'.symm)
      cases hYY
      exact ⟨X', Z', .comp a' b', hX, hZ, lift_binary_heq hX hY hZ ha hb⟩
  | tensor a b iha ihb =>
      obtain ⟨X', Y', a', hX, hY, ha⟩ := iha (fun _ hx => h (Or.inr (Or.inl hx)))
      obtain ⟨Z', W', b', hZ, hW, hb⟩ := ihb (fun _ hx => h (Or.inr (Or.inr hx)))
      exact ⟨.tensor X' Z', .tensor Y' W', .tensor a' b',
        congrArg₂ TensorShape.tensor hX hZ, congrArg₂ TensorShape.tensor hY hW,
        lift_tensor_heq hX hY hZ hW ha hb⟩
  | add a b iha ihb =>
      obtain ⟨X', Y', a', hX, hY, ha⟩ := iha (fun _ hx => h (Or.inr (Or.inl hx)))
      obtain ⟨X'', Y'', b', hX', hY', hb⟩ := ihb (fun _ hx => h (Or.inr (Or.inr hx)))
      have hXX : X' = X'' := shape_rename_injective U.names.property.1 (hX.trans hX'.symm)
      have hYY : Y' = Y'' := shape_rename_injective U.names.property.1 (hY.trans hY'.symm)
      cases hXX
      cases hYY
      exact ⟨X', Y', .add a' b', hX, hY, lift_add_heq hX hY ha hb⟩
  | smul r a iha =>
      obtain ⟨X', Y', a', hX, hY, ha⟩ := iha (fun _ hx => h (Or.inr hx))
      exact ⟨X', Y', .smul r a', hX, hY, lift_smul_heq hX hY ha r⟩

omit [CommRing k] in
/-- Lift both sides of a supported written equation and align their boundaries using
injectivity of the context inclusion. This is the existence step underlying the unique
equation used at restricted proof-tree nodes. -/
private theorem Context.liftEquation_existence (U : Context P) (e : TensorLaw k P.signature)
    (h : lawSupport P e ⊆ U.kept) :
    ∃ l : TensorLaw k U.selected.signature, l.rename U.names.val = e := by
  obtain ⟨X', Y', a, hX, hY, ha⟩ := expression_lift_exists U e.left
    (fun _ hx => h (Or.inl hx))
  obtain ⟨X'', Y'', b, hX', hY', hb⟩ := expression_lift_exists U e.right
    (fun _ hx => h (Or.inr hx))
  have hXX : X' = X'' := shape_rename_injective U.names.property.1 (hX.trans hX'.symm)
  have hYY : Y' = Y'' := shape_rename_injective U.names.property.1 (hY.trans hY'.symm)
  cases hXX
  cases hYY
  refine ⟨⟨X', Y', a, b⟩, ?_⟩
  exact tensorLaw_ext_heq hX hY ha hb

/-- An expression paired with its source and target shapes, used as the codomain of the
syntactic retraction. Packing permits recursion before it is known that a target
expression comes from the smaller signature. -/
private abbrev PackedExpression (S : Signature.{u}) :=
  (X : TensorShape S.SortType) × (Y : TensorShape S.SortType) × TensorExpression k S X Y

/-- Expose a typed expression as the boundary-and-program package used by
`expressionRetraction`. Its projections keep the written source and target available for
partial constructor reconstruction. -/
private def packExpression {S : Signature.{u}} {X Y : TensorShape S.SortType}
    (a : TensorExpression k S X Y) : PackedExpression (k := k) S := ⟨X, Y, a⟩

/-- Default packed program for retraction branches outside the image or with incompatible
boundaries. The retraction is only used as a left inverse on renamed expressions, where
these fallback branches are excluded. -/
private def fallbackExpression (S : Signature.{u}) : PackedExpression (k := k) S :=
  packExpression (.zero .unit .unit)

/-- Rebuild composition from packed programs when their intermediate shapes agree, and
return the fallback otherwise. The boundary check makes the retraction total without
assuming every target program lies in the image. -/
private def packedComp {S : Signature.{u}} :
    PackedExpression (k := k) S → PackedExpression (k := k) S → PackedExpression (k := k) S
  | ⟨X, Y, a⟩, ⟨Y', Z, b⟩ =>
    if h : Y = Y' then by cases h; exact packExpression (.comp a b)
    else fallbackExpression S

/-- Rebuild a tensor node from two packed expressions, retaining both ordered branches.
Unlike composition, the tensor constructor requires no boundary compatibility test. -/
private def packedTensor {S : Signature.{u}} :
    PackedExpression (k := k) S → PackedExpression (k := k) S → PackedExpression (k := k) S
  | ⟨_, _, a⟩, ⟨_, _, b⟩ => packExpression (.tensor a b)

/-- Rebuild a sum only when the packed programs have the same source and target. The
fallback handles unrelated target expressions; renamed parallel inputs satisfy both
checks in the left-inverse proof. -/
private def packedAdd {S : Signature.{u}} :
    PackedExpression (k := k) S → PackedExpression (k := k) S → PackedExpression (k := k) S
  | ⟨X, Y, a⟩, ⟨X', Y', b⟩ =>
    if hX : X = X' then
      if hY : Y = Y' then by cases hX; cases hY; exact packExpression (.add a b)
      else fallbackExpression S
    else fallbackExpression S

/-- Apply the original coefficient to a packed restricted program without changing its
boundaries. This supplies the scalar case of the expression retraction. -/
private def packedSmul {S : Signature.{u}} (r : k) :
    PackedExpression (k := k) S → PackedExpression (k := k) S
  | ⟨_, _, a⟩ => packExpression (.smul r a)

/-- Construct the packed preimage of an argument permutation using the supplied ordered-list
preimages. Injectivity of the subsignature recovers sort compatibility and the original
position bijection. -/
private def packedPermute {S T : Signature.{u}} (n : Subsignature S T)
    (Γ' Δ' : List S.SortType) {Γ Δ : List T.SortType}
    (hΓ : Γ'.map n.val.onSort = Γ) (hΔ : Δ'.map n.val.onSort = Δ)
    (e : TensorPosition Γ ≃ TensorPosition Δ) (sorts : ∀ i, i.1 = (e i).1) :
    PackedExpression (k := k) S := by
  subst Γ
  subst Δ
  let h := position_equiv_lift n.val.onSort n.property.1 e sorts
  exact packExpression (.permuteArguments h.choose h.choose_spec.1)

/-- Recover a combine constructor from preimages of its two input lists and output list. The
lifted sum-position bijection preserves which input block each ordered port belongs to. -/
private def packedCombine {S T : Signature.{u}} (n : Subsignature S T)
    (Γ' Δ' Θ' : List S.SortType) {Γ Δ Θ : List T.SortType}
    (hΓ : Γ'.map n.val.onSort = Γ) (hΔ : Δ'.map n.val.onSort = Δ)
    (hΘ : Θ'.map n.val.onSort = Θ)
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1) :
    PackedExpression (k := k) S := by
  subst Γ
  subst Δ
  subst Θ
  let h := sum_position_equiv_lift n.val.onSort n.property.1 e sorts
  exact packExpression (.combineArguments h.choose h.choose_spec.1)

/-- Recover a split constructor using the same block-sensitive position data as combine.
Ordered-list preimage equalities and the subsignature's injectivity justify the
reconstructed wiring. -/
private def packedSplit {S T : Signature.{u}} (n : Subsignature S T)
    (Γ' Δ' Θ' : List S.SortType) {Γ Δ Θ : List T.SortType}
    (hΓ : Γ'.map n.val.onSort = Γ) (hΔ : Δ'.map n.val.onSort = Δ)
    (hΘ : Θ'.map n.val.onSort = Θ)
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1) :
    PackedExpression (k := k) S := by
  subst Γ
  subst Δ
  subst Θ
  let h := sum_position_equiv_lift n.val.onSort n.property.1 e sorts
  exact packExpression (.splitArguments h.choose h.choose_spec.1)

/-- Choose a shape preimage when one exists and otherwise return `none`. This partial lookup
supports a total expression retraction without imposing image membership on arbitrary
target shapes. -/
private def shapePreimage {S T : Signature.{u}} (n : Subsignature S T)
    (X : TensorShape T.SortType) : Option (TensorShape S.SortType) :=
  if h : ∃ X' : TensorShape S.SortType, X'.rename n.val.onSort = X then some h.choose else none

/-- Syntactically retract target expressions into packed source expressions, using defaults
outside the image. It is a proof device for injectivity of renaming, not a context
restriction algorithm: its left-inverse theorem only concerns expressions already
renamed from the source. -/
private def expressionRetraction {S T : Signature.{u}} (n : Subsignature S T) :
    {X Y : TensorShape T.SortType} → TensorExpression k T X Y → PackedExpression (k := k) S
  | _, _, .id X =>
    match shapePreimage n X with
    | some X' => packExpression (.id X')
    | _ => fallbackExpression S
  | _, _, .zero X Y =>
    match shapePreimage n X, shapePreimage n Y with
    | some X', some Y' => packExpression (.zero X' Y')
    | _, _ => fallbackExpression S
  | _, _, .swap X Y =>
    match shapePreimage n X, shapePreimage n Y with
    | some X', some Y' => packExpression (.swap X' Y')
    | _, _ => fallbackExpression S
  | _, _, .assoc X Y Z =>
    match shapePreimage n X, shapePreimage n Y, shapePreimage n Z with
    | some X', some Y', some Z' => packExpression (.assoc X' Y' Z')
    | _, _, _ => fallbackExpression S
  | _, _, .assocInv X Y Z =>
    match shapePreimage n X, shapePreimage n Y, shapePreimage n Z with
    | some X', some Y', some Z' => packExpression (.assocInv X' Y' Z')
    | _, _, _ => fallbackExpression S
  | _, _, .leftUnit X =>
    match shapePreimage n X with
    | some X' => packExpression (.leftUnit X')
    | _ => fallbackExpression S
  | _, _, .leftUnitInv X =>
    match shapePreimage n X with
    | some X' => packExpression (.leftUnitInv X')
    | _ => fallbackExpression S
  | _, _, .rightUnit X =>
    match shapePreimage n X with
    | some X' => packExpression (.rightUnit X')
    | _ => fallbackExpression S
  | _, _, .rightUnitInv X =>
    match shapePreimage n X with
    | some X' => packExpression (.rightUnitInv X')
    | _ => fallbackExpression S
  | _, _, .total f =>
    if h : ∃ f' : S.Total, n.val.onTotal f' = f then
      packExpression (.total h.choose)
    else fallbackExpression S
  | _, _, .quantity q =>
    if h : ∃ q' : S.Quantity, n.val.onQuantity q' = q then
      packExpression (.quantity h.choose)
    else fallbackExpression S
  | _, _, .emptyArguments => packExpression .emptyArguments
  | _, _, .emptyArgumentsInv => packExpression .emptyArgumentsInv
  | _, _, .singleArgument s =>
    if h : ∃ s' : S.SortType, n.val.onSort s' = s then packExpression (.singleArgument h.choose)
    else fallbackExpression S
  | _, _, .singleArgumentInv s =>
    if h : ∃ s' : S.SortType, n.val.onSort s' = s then packExpression (.singleArgumentInv h.choose)
    else fallbackExpression S
  | _, _, .permuteArguments (Γ := Γ) (Δ := Δ) e sorts =>
    if hΓ : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ then
    if hΔ : ∃ Δ' : List S.SortType, Δ'.map n.val.onSort = Δ then
      packedPermute n hΓ.choose hΔ.choose hΓ.choose_spec hΔ.choose_spec e sorts
    else fallbackExpression S
    else fallbackExpression S
  | _, _, .combineArguments (Γ := Γ) (Δ := Δ) (Θ := Θ) e sorts =>
    if hΓ : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ then
    if hΔ : ∃ Δ' : List S.SortType, Δ'.map n.val.onSort = Δ then
    if hΘ : ∃ Θ' : List S.SortType, Θ'.map n.val.onSort = Θ then
      packedCombine n hΓ.choose hΔ.choose hΘ.choose hΓ.choose_spec hΔ.choose_spec hΘ.choose_spec e sorts
    else fallbackExpression S
    else fallbackExpression S
    else fallbackExpression S
  | _, _, .splitArguments (Γ := Γ) (Δ := Δ) (Θ := Θ) e sorts =>
    if hΓ : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ then
    if hΔ : ∃ Δ' : List S.SortType, Δ'.map n.val.onSort = Δ then
    if hΘ : ∃ Θ' : List S.SortType, Θ'.map n.val.onSort = Θ then
      packedSplit n hΓ.choose hΔ.choose hΘ.choose hΓ.choose_spec hΔ.choose_spec hΘ.choose_spec e sorts
    else fallbackExpression S
    else fallbackExpression S
    else fallbackExpression S
  | _, _, .comp a b => packedComp (expressionRetraction n a) (expressionRetraction n b)
  | _, _, .tensor a b => packedTensor (expressionRetraction n a) (expressionRetraction n b)
  | _, _, .add a b => packedAdd (expressionRetraction n a) (expressionRetraction n b)
  | _, _, .smul r a => packedSmul r (expressionRetraction n a)

/-- On a renamed shape, the subsignature's injective sort map forces the chosen preimage to
be the original shape. This discharges the shape-lookup branches in the expression
retraction proof. -/
private theorem shapePreimage_rename {S T : Signature.{u}} (n : Subsignature S T)
    (X : TensorShape S.SortType) : shapePreimage n (X.rename n.val.onSort) = some X := by
  have hx : ∃ X' : TensorShape S.SortType, X'.rename n.val.onSort = X.rename n.val.onSort := ⟨X, rfl⟩
  have hc : hx.choose = X := shape_rename_injective n.property.1 hx.choose_spec
  simp only [shapePreimage, dif_pos hx, hc]

omit [CommRing k] in
/-- The packed retraction respects heterogeneous equality after its input boundaries are
identified. Packing turns those dependent equalities into ordinary equality for the
proof that expression renaming is injective. -/
private theorem expressionRetraction_heq {S T : Signature.{u}} (n : Subsignature S T)
    {X Y X' Y' : TensorShape T.SortType}
    {a : TensorExpression k T X Y} {a' : TensorExpression k T X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') :
    expressionRetraction n a = expressionRetraction n a' := by
  cases hX; cases hY; cases ha; rfl

/-- Renaming a position bijection is conjugation by canonical position equivalences, so it
reflects equality even without injectivity of the sort map. This recovers the exact
permutation chosen by the retraction. -/
private theorem renamePositionEquiv_injective {A B : Type u} (f : A → B) {Γ Δ : List A} :
    Function.Injective (renamePositionEquiv f (Γ := Γ) (Δ := Δ)) := by
  intro a b h
  apply Equiv.ext
  intro i
  have hi := congrArg (fun w : TensorPosition (Γ.map f) ≃ TensorPosition (Δ.map f) =>
    (TensorPosition.mapEquiv f Δ).symm (w (TensorPosition.mapEquiv f Γ i))) h
  simpa only [renamePositionEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] using hi

/-- The canonical equivalences for renamed argument positions reflect equality of block-
sensitive bijections. This identifies the retraction's combine and split wiring with the
original wiring. -/
private theorem renameSumPositionEquiv_injective {A B : Type u} (f : A → B) {Γ Δ Θ : List A} :
    Function.Injective (renameSumPositionEquiv f (Γ := Γ) (Δ := Δ) (Θ := Θ)) := by
  intro a b h
  apply Equiv.ext
  intro i
  have hi := congrArg (fun w : TensorPosition (Γ.map f) ⊕ TensorPosition (Δ.map f) ≃
      TensorPosition (Θ.map f) => (TensorPosition.mapEquiv f Θ).symm
      (w (Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ) i))) h
  simpa only [renameSumPositionEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] using hi

omit [CommRing k] in
/-- Equality of position bijections determines the written permutation constructor
independently of the sort-compatibility proofs. This removes proof-field differences in
the retraction's permutation case. -/
private theorem permute_congr {S : Signature.{u}} {Γ Δ : List S.SortType}
    {e e' : TensorPosition Γ ≃ TensorPosition Δ}
    {p : ∀ i, i.1 = (e i).1} {p' : ∀ i, i.1 = (e' i).1} (h : e = e') :
    TensorExpression.permuteArguments (R := k) (sig := S) e p = .permuteArguments e' p' := by
  cases h; rfl

omit [CommRing k] in
/-- Identify combine expressions once their block-sensitive position bijections agree.
Compatibility proofs carry no additional syntax, allowing a chosen lifted bijection to
reconstruct the original expression. -/
private theorem combine_congr {S : Signature.{u}} {Γ Δ Θ : List S.SortType}
    {e e' : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ}
    {p : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1}
    {p' : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e' i).1} (h : e = e') :
    TensorExpression.combineArguments (R := k) (sig := S) e p = .combineArguments e' p' := by
  cases h; rfl

omit [CommRing k] in
/-- Identify split expressions from equality of their position bijections, ignoring proof-
field choices. This closes the split case of the syntactic left-inverse argument. -/
private theorem split_congr {S : Signature.{u}} {Γ Δ Θ : List S.SortType}
    {e e' : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ}
    {p : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1}
    {p' : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e' i).1} (h : e = e') :
    TensorExpression.splitArguments (R := k) (sig := S) e p = .splitArguments e' p' := by
  cases h; rfl

omit [CommRing k] in
/-- Recover the original packed permutation when its wiring was obtained by renaming.
Injectivity of conjugation removes the arbitrary choice made while lifting the position
bijection. -/
private theorem packedPermute_rename {S T : Signature.{u}} (n : Subsignature S T)
    {Γ Δ : List S.SortType} (e : TensorPosition Γ ≃ TensorPosition Δ)
    (sorts : ∀ i, i.1 = (e i).1) :
    packedPermute n Γ Δ rfl rfl (renamePositionEquiv n.val.onSort e)
      (renamePositionEquiv_sorts n.val.onSort e sorts) = packExpression (k := k) (.permuteArguments e sorts) := by
  unfold packedPermute
  have hc := renamePositionEquiv_injective n.val.onSort
    (position_equiv_lift n.val.onSort n.property.1 (renamePositionEquiv n.val.onSort e)
      (renamePositionEquiv_sorts n.val.onSort e sorts)).choose_spec.2
  exact congrArg packExpression (permute_congr hc)

omit [CommRing k] in
/-- The packed combine reconstruction is exact on renamed block-sensitive wiring. This
supplies the combine case of the retraction identity without choosing a new ordering of
ports. -/
private theorem packedCombine_rename {S T : Signature.{u}} (n : Subsignature S T)
    {Γ Δ Θ : List S.SortType} (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1) :
    packedCombine n Γ Δ Θ rfl rfl rfl (renameSumPositionEquiv n.val.onSort e)
      (renameSumPositionEquiv_sorts n.val.onSort e sorts) = packExpression (k := k) (.combineArguments e sorts) := by
  unfold packedCombine
  have hc := renameSumPositionEquiv_injective n.val.onSort
    (sum_position_equiv_lift n.val.onSort n.property.1 (renameSumPositionEquiv n.val.onSort e)
      (renameSumPositionEquiv_sorts n.val.onSort e sorts)).choose_spec.2
  exact congrArg packExpression (combine_congr hc)

omit [CommRing k] in
/-- The packed split reconstruction recovers the original expression on renamed wiring. The
proof identifies the chosen preimage bijection, preserving both output blocks and their
ordered positions. -/
private theorem packedSplit_rename {S T : Signature.{u}} (n : Subsignature S T)
    {Γ Δ Θ : List S.SortType} (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (sorts : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1) :
    packedSplit n Γ Δ Θ rfl rfl rfl (renameSumPositionEquiv n.val.onSort e)
      (renameSumPositionEquiv_sorts n.val.onSort e sorts) = packExpression (k := k) (.splitArguments e sorts) := by
  unfold packedSplit
  have hc := renameSumPositionEquiv_injective n.val.onSort
    (sum_position_equiv_lift n.val.onSort n.property.1 (renameSumPositionEquiv n.val.onSort e)
      (renameSumPositionEquiv_sorts n.val.onSort e sorts)).choose_spec.2
  exact congrArg packExpression (split_congr hc)

omit [CommRing k] in
/-- The packed syntactic retraction is a left inverse to renaming along a subsignature. All
fallback cases disappear on image inputs, giving the equality-reflection tool used for
unique context lifts. -/
private theorem expressionRetraction_rename {S T : Signature.{u}} (n : Subsignature S T)
    {X Y : TensorShape S.SortType} (e : TensorExpression k S X Y) :
    expressionRetraction n (e.rename n.val) = packExpression e := by
  induction e with
  | id X =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | zero X Y =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | swap X Y =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | assoc X Y Z =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | assocInv X Y Z =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | leftUnit X =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | leftUnitInv X =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | rightUnit X =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | rightUnitInv X =>
      simp only [TensorExpression.rename, expressionRetraction, shapePreimage_rename]
  | emptyArguments => rfl
  | emptyArgumentsInv => rfl
  | singleArgument s =>
      have hs : ∃ s', n.val.onSort s' = n.val.onSort s := ⟨s, rfl⟩
      have hc : hs.choose = s := n.property.1 hs.choose_spec
      simp only [TensorExpression.rename, expressionRetraction, dif_pos hs]
      exact congrArg (fun s => packExpression (TensorExpression.singleArgument s)) hc
  | singleArgumentInv s =>
      have hs : ∃ s', n.val.onSort s' = n.val.onSort s := ⟨s, rfl⟩
      have hc : hs.choose = s := n.property.1 hs.choose_spec
      simp only [TensorExpression.rename, expressionRetraction, dif_pos hs]
      exact congrArg (fun s => packExpression (TensorExpression.singleArgumentInv s)) hc
  | total f =>
      have hf : ∃ f', n.val.onTotal f' = n.val.onTotal f := ⟨f, rfl⟩
      have hc : hf.choose = f := n.property.2.1 hf.choose_spec
      have ht := n.val.totalArity f
      have hX := congrArg (fun a : Arity T.SortType => TensorShape.arguments a.inputs) ht
      have hY := congrArg (fun a : Arity T.SortType => TensorShape.sort a.output) ht
      have he : HEq ((TensorExpression.total f : TensorExpression k S _ _).rename n.val)
          (TensorExpression.total (R := k) (n.val.onTotal f)) := by
        simp only [TensorExpression.rename, cast_heq_iff_heq]
        rfl
      rw [expressionRetraction_heq n hX hY he]
      simp only [expressionRetraction, dif_pos hf]
      exact congrArg (fun f => packExpression (TensorExpression.total f)) hc
  | quantity q =>
      have hq : ∃ q', n.val.onQuantity q' = n.val.onQuantity q := ⟨q, rfl⟩
      have hc : hq.choose = q := n.property.2.2.2.2 hq.choose_spec
      have ht := n.val.quantityArity q
      have hX := congrArg (fun a : Arity T.SortType => TensorShape.arguments a.inputs) ht
      have hY := congrArg (fun a : Arity T.SortType => TensorShape.sort a.output) ht
      have he : HEq ((TensorExpression.quantity q : TensorExpression k S _ _).rename n.val)
          (TensorExpression.quantity (R := k) (n.val.onQuantity q)) := by
        simp only [TensorExpression.rename, cast_heq_iff_heq]
        rfl
      rw [expressionRetraction_heq n hX hY he]
      simp only [expressionRetraction, dif_pos hq]
      exact congrArg (fun q => packExpression (TensorExpression.quantity q)) hc
  | @permuteArguments Γ Δ e sorts =>
      have hΓ : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ.map n.val.onSort := ⟨Γ, rfl⟩
      have hcΓ : hΓ.choose = Γ := list_map_injective n.property.1 hΓ.choose_spec
      have hΔ : ∃ Δ' : List S.SortType, Δ'.map n.val.onSort = Δ.map n.val.onSort := ⟨Δ, rfl⟩
      have hcΔ : hΔ.choose = Δ := list_map_injective n.property.1 hΔ.choose_spec
      simp only [TensorExpression.rename, expressionRetraction, dif_pos hΓ, dif_pos hΔ, hcΓ, hcΔ]
      exact packedPermute_rename n e sorts
  | @combineArguments Γ Δ Θ e sorts =>
      have hΓ : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ.map n.val.onSort := ⟨Γ, rfl⟩
      have hcΓ : hΓ.choose = Γ := list_map_injective n.property.1 hΓ.choose_spec
      have hΔ : ∃ Δ' : List S.SortType, Δ'.map n.val.onSort = Δ.map n.val.onSort := ⟨Δ, rfl⟩
      have hcΔ : hΔ.choose = Δ := list_map_injective n.property.1 hΔ.choose_spec
      have hΘ : ∃ Θ' : List S.SortType, Θ'.map n.val.onSort = Θ.map n.val.onSort := ⟨Θ, rfl⟩
      have hcΘ : hΘ.choose = Θ := list_map_injective n.property.1 hΘ.choose_spec
      simp only [TensorExpression.rename, expressionRetraction, dif_pos hΓ, dif_pos hΔ, dif_pos hΘ, hcΓ, hcΔ, hcΘ]
      exact packedCombine_rename n e sorts
  | @splitArguments Γ Δ Θ e sorts =>
      have hΓ : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ.map n.val.onSort := ⟨Γ, rfl⟩
      have hcΓ : hΓ.choose = Γ := list_map_injective n.property.1 hΓ.choose_spec
      have hΔ : ∃ Δ' : List S.SortType, Δ'.map n.val.onSort = Δ.map n.val.onSort := ⟨Δ, rfl⟩
      have hcΔ : hΔ.choose = Δ := list_map_injective n.property.1 hΔ.choose_spec
      have hΘ : ∃ Θ' : List S.SortType, Θ'.map n.val.onSort = Θ.map n.val.onSort := ⟨Θ, rfl⟩
      have hcΘ : hΘ.choose = Θ := list_map_injective n.property.1 hΘ.choose_spec
      simp only [TensorExpression.rename, expressionRetraction, dif_pos hΓ, dif_pos hΔ, dif_pos hΘ, hcΓ, hcΔ, hcΘ]
      exact packedSplit_rename n e sorts
  | comp a b iha ihb =>
      change packedComp (expressionRetraction n (a.rename n.val))
        (expressionRetraction n (b.rename n.val)) = _
      rw [iha, ihb]
      simp [packExpression, packedComp]
  | tensor a b iha ihb =>
      change packedTensor (expressionRetraction n (a.rename n.val))
        (expressionRetraction n (b.rename n.val)) = _
      rw [iha, ihb]
      rfl
  | add a b iha ihb =>
      change packedAdd (expressionRetraction n (a.rename n.val))
        (expressionRetraction n (b.rename n.val)) = _
      rw [iha, ihb]
      simp [packExpression, packedAdd]
  | smul r a iha =>
      change packedSmul r (expressionRetraction n (a.rename n.val)) = _
      rw [iha]
      rfl

omit [CommRing k] in
/-- Auxiliary API for the selected declaration contexts of Section 7.1: an inclusion
reflects equality of the complete typed expression syntax. -/
theorem expression_rename_injective {S T : Signature.{u}} (n : Subsignature S T)
    {X Y X' Y' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {b : TensorExpression k S X' Y'}
    (hX : X.rename n.val.onSort = X'.rename n.val.onSort)
    (hY : Y.rename n.val.onSort = Y'.rename n.val.onSort)
    (h : HEq (a.rename n.val) (b.rename n.val)) : HEq a b := by
  have hp := expressionRetraction_heq n hX hY h
  rw [expressionRetraction_rename, expressionRetraction_rename] at hp
  have hXX : X = X' := shape_rename_injective n.property.1 hX
  have hYY : Y = Y' := shape_rename_injective n.property.1 hY
  cases hXX
  cases hYY
  exact heq_of_eq (by cases hp; rfl)

omit [CommRing k] in
/-- Extract heterogeneous equality of the two programs from equality of dependent equation
packages. This connects whole-equation equality to the expression injectivity API used
for context lifting. -/
private theorem law_fields_heq {S : Signature.{u}} {a b : TensorLaw k S} (h : a = b) :
    HEq a.left b.left ∧ HEq a.right b.right := by
  cases h
  exact ⟨HEq.rfl, HEq.rfl⟩

omit [CommRing k] in
/-- Auxiliary API for the selected declaration contexts of Section 7.1: reembedding
a written Law along a named inclusion determines that Law uniquely. -/
theorem law_rename_injective {S T : Signature.{u}} (n : Subsignature S T) :
    Function.Injective (TensorLaw.rename (R := k) n.val) := by
  intro a b h
  have hX := congrArg TensorLaw.source h
  have hY := congrArg TensorLaw.target h
  have ha := (law_fields_heq h).1
  have hb := (law_fields_heq h).2
  exact tensorLaw_ext_heq (shape_rename_injective n.property.1 hX)
    (shape_rename_injective n.property.1 hY)
    (expression_rename_injective n hX hY ha) (expression_rename_injective n hX hY hb)

omit [CommRing k] in
/-- A written equation whose complete support is retained is an equation over the
smaller typed signature. Reembedding reconstructs its entire syntax. -/
theorem Context.liftEquation_exists (U : Context P) (e : TensorLaw k P.signature)
    (h : lawSupport P e ⊆ U.kept) :
    ∃! l : TensorLaw k U.selected.signature, l.rename U.names.val = e := by
  obtain ⟨l, hl⟩ := U.liftEquation_existence e h
  exact ⟨l, hl, fun m hm => law_rename_injective U.names (hm.trans hl.symm)⟩

/-- Choose the unique smaller written equation guaranteed by complete support containment.
Restriction uses this fixed equation at each node; uniqueness follows from the actual
named inclusion rather than equality modulo derivability. -/
def Context.liftEquation (U : Context P) (e : TensorLaw k P.signature) (h : lawSupport P e ⊆ U.kept) :
    TensorLaw k U.selected.signature := (U.liftEquation_exists e h).exists.choose

omit [CommRing k] in
/-- The chosen equation lift reembeds to its original written equation. This specification
connects nodewise restriction to reembedding and transfers validity to the selected
context. -/
private theorem Context.liftEquation_rename (U : Context P) (e : TensorLaw k P.signature)
    (h : lawSupport P e ⊆ U.kept) : (U.liftEquation e h).rename U.names.val = e :=
  (U.liftEquation_exists e h).exists.choose_spec

/-- Total shape retraction preserving tensor structure and ordered argument lists on the
inclusion's image. Defaults for missing sorts or lists allow a fixed return type for
`Context.liftTerm`; supported inputs are later shown to avoid loss of information. -/
private def unshape {S T : Signature.{u}} (n : Subsignature S T) :
    TensorShape T.SortType → TensorShape S.SortType
  | .unit => .unit
  | .sort s => if h : ∃ s', n.val.onSort s' = s then .sort h.choose else .unit
  | .arguments Γ =>
      if h : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ then .arguments h.choose
      else .arguments []
  | .tensor X Y => .tensor (unshape n X) (unshape n Y)

/-- The total shape retraction fixes every source shape after renaming along an injective
inclusion. This identifies the canonical boundaries used by term lifts with any
independently constructed preimages. -/
private theorem unshape_rename {S T : Signature.{u}} (n : Subsignature S T)
    (X : TensorShape S.SortType) : unshape n (X.rename n.val.onSort) = X := by
  induction X with
  | unit => rfl
  | sort s =>
      have hs : ∃ s', n.val.onSort s' = n.val.onSort s := ⟨s, rfl⟩
      have hc : hs.choose = s := n.property.1 hs.choose_spec
      simp only [TensorShape.rename, unshape, dif_pos hs, hc]
  | arguments Γ =>
      have hΓ : ∃ Γ' : List S.SortType, Γ'.map n.val.onSort = Γ.map n.val.onSort := ⟨Γ, rfl⟩
      have hc : hΓ.choose = Γ := list_map_injective n.property.1 hΓ.choose_spec
      simp only [TensorShape.rename, unshape, dif_pos hΓ, hc]
  | tensor X Y ihX ihY => exact congrArg₂ TensorShape.tensor ihX ihY

/-- A shape whose sorts are retained is recovered after reembedding its canonical preimage.
The support-derived image hypothesis ensures the total retraction's defaults cannot
alter supported boundary data. -/
private theorem unshape_forward {S T : Signature.{u}} (n : Subsignature S T)
    (X : TensorShape T.SortType) (h : shapeSorts X ⊆ Set.range n.val.onSort) :
    (unshape n X).rename n.val.onSort = X := by
  obtain ⟨X', hX⟩ := shape_lift_exists n.val.onSort X h
  rw [← hX, unshape_rename]

omit [CommRing k] in
/-- Place a supported program at the canonical `unshape` boundaries. Existence follows from
constructorwise lifting, while injectivity identifies the initially chosen boundary
preimages with these fixed ones. -/
private theorem Context.liftTerm_exists (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e : TensorExpression k P.signature X Y)
    (h : expressionSupport P e ⊆ U.kept) :
    ∃ a : TensorExpression k U.selected.signature (unshape U.names X) (unshape U.names Y),
      HEq (a.rename U.names.val) e := by
  obtain ⟨X', Y', a, hX, hY, ha⟩ := expression_lift_exists U e h
  have hx : unshape U.names X = X' := by rw [← hX, unshape_rename]
  have hy : unshape U.names Y = Y' := by rw [← hY, unshape_rename]
  cases hx
  cases hy
  exact ⟨a, ha⟩

/-- Choose a supported expression's preimage at canonical restricted boundaries. This
internal choice lets validity restriction combine lifted programs without repeatedly
choosing and reconciling their boundary shapes. -/
private def Context.liftTerm (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e : TensorExpression k P.signature X Y)
    (h : expressionSupport P e ⊆ U.kept) :
    TensorExpression k U.selected.signature (unshape U.names X) (unshape U.names Y) :=
  (U.liftTerm_exists e h).choose

omit [CommRing k] in
/-- Reembedding the chosen term lift recovers the complete original program heterogeneously.
This is the specification used to identify lifted constructor expressions and equations
by inclusion injectivity. -/
private theorem Context.liftTerm_rename (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e : TensorExpression k P.signature X Y)
    (h : expressionSupport P e ⊆ U.kept) : HEq ((U.liftTerm e h).rename U.names.val) e :=
  (U.liftTerm_exists e h).choose_spec

omit [CommRing k] in
/-- Transport a structural expression parameterized by one shape across a shape equality.
Structural leaf reconstruction uses this to compare its renamed constructor with the
original written one. -/
private theorem lift_unary_shape_heq {S : Signature.{u}}
    {a b : TensorShape S.SortType → TensorShape S.SortType}
    {F : (X : TensorShape S.SortType) → TensorExpression k S (a X) (b X)}
    {X X' : TensorShape S.SortType} (h : X = X') : HEq (F X) (F X') := by
  cases h; rfl

omit [CommRing k] in
/-- Transport a structural expression parameterized by two shapes across their equalities.
This handles dependent boundaries of swaps and related structural constructors during
restriction. -/
private theorem lift_binary_shape_heq {S : Signature.{u}}
    {a b : TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType}
    {F : (X Y : TensorShape S.SortType) → TensorExpression k S (a X Y) (b X Y)}
    {X Y X' Y' : TensorShape S.SortType} (hX : X = X') (hY : Y = Y') :
    HEq (F X Y) (F X' Y') := by
  cases hX; cases hY; rfl

omit [CommRing k] in
/-- Transport a three-shape structural constructor after all shape parameters have been
identified. Associators use this helper so their tensor brackets and boundaries remain
those of the original leaf. -/
private theorem lift_ternary_shape_heq {S : Signature.{u}}
    {a b : TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType}
    {F : (X Y Z : TensorShape S.SortType) → TensorExpression k S (a X Y Z) (b X Y Z)}
    {X Y Z X' Y' Z' : TensorShape S.SortType}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') : HEq (F X Y Z) (F X' Y' Z') := by
  cases hX; cases hY; cases hZ; rfl

omit [CommRing k] in
/-- Transfer a wiring comparison across heterogeneous equality of its two typed programs.
This converts the original comparison to one between reembedded lifts before reflecting
wiring into the smaller signature. -/
private theorem sameWiring_heq {S : Signature.{u}} {X Y X' Y' : TensorShape S.SortType}
    {a b : TensorExpression k S X Y} {a' b' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') (hb : HEq b b')
    (h : SameWiring a b) : SameWiring a' b' := by
  cases hX; cases hY; cases ha; cases hb; exact h

/-- Reconstruct an identity-before-program structural leaf using the supported program's
canonical lift. Complete equation support retains the identity boundary, so the original
rule tag remains valid after restriction. -/
private theorem structural_lift_idComp (U : Context P) (e : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.comp (.id _) e) e) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.id _) e) e) ∧ StructuralEquation k U.selected.signature .idComp L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  refine ⟨equation (.comp (.id (unshape U.names X)) e') e', ?_, .idComp e'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_binary_heq hX hX hY (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) hX) h_e) h_e

/-- Reconstruct a program-before-identity leaf over the selected context. The equation-
support premise supplies the output boundary as well as the program, preserving the
original structural rule rather than searching for a replacement proof. -/
private theorem structural_lift_compId (U : Context P) (e : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.comp e (.id _)) e) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp e (.id _)) e) ∧ StructuralEquation k U.selected.signature .compId L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  refine ⟨equation (.comp e' (.id (unshape U.names Y))) e', ?_, .compId e'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_binary_heq hX hY hY h_e (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) hY)) h_e

/-- Lift the three programs and both written composition bracketings of an associativity
leaf. Support retains the intermediate shapes needed to keep this exact `.assoc`
inference valid in the smaller signature. -/
private theorem structural_lift_assoc (U : Context P) (a : TensorExpression k P.signature X₀ X) (b : TensorExpression k P.signature X Y) (c : TensorExpression k P.signature Y Z)
    (h : lawSupport P (equation (.comp (.comp a b) c) (.comp a (.comp b c))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.comp a b) c) (.comp a (.comp b c))) ∧ StructuralEquation k U.selected.signature .assoc L' := by
  have hX₀ : (unshape U.names X₀).rename U.names.val.onSort = X₀ :=
    unshape_forward U.names X₀ (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_a : expressionSupport P a ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let a' := U.liftTerm a hs_a
  have h_a : HEq (a'.rename U.names.val) a := U.liftTerm_rename a hs_a
  have hs_b : expressionSupport P b ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let b' := U.liftTerm b hs_b
  have h_b : HEq (b'.rename U.names.val) b := U.liftTerm_rename b hs_b
  have hs_c : expressionSupport P c ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let c' := U.liftTerm c hs_c
  have h_c : HEq (c'.rename U.names.val) c := U.liftTerm_rename c hs_c
  refine ⟨equation (.comp (.comp a' b') c') (.comp a' (.comp b' c')), ?_, .assoc a' b' c'⟩
  exact tensorLaw_ext_heq hX₀ hZ
    (lift_binary_heq hX₀ hY hZ (lift_binary_heq hX₀ hX hY h_a h_b) h_c) (lift_binary_heq hX₀ hX hZ h_a (lift_binary_heq hX hY hZ h_b h_c))

/-- Rebuild the double-swap cancellation leaf from retained boundary shapes. The resulting
equation reembeds literally, preserving this chosen structural justification within a
restricted tree. -/
private theorem structural_lift_swapSwap (U : Context P) X Y
    (h : lawSupport P (equation (.comp (.swap X Y) (.swap Y X)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.swap X Y) (.swap Y X)) (.id _)) ∧ StructuralEquation k U.selected.signature .swapSwap L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  refine ⟨equation (.comp (.swap (unshape U.names X) (unshape U.names Y)) (.swap (unshape U.names Y) (unshape U.names X))) (.id (.tensor (unshape U.names X) (unshape U.names Y))), ?_, .swapSwap (unshape U.names X) (unshape U.names Y)⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX hY) (congrArg₂ TensorShape.tensor hX hY)
    (lift_binary_heq (congrArg₂ TensorShape.tensor hX hY) (congrArg₂ TensorShape.tensor hY hX) (congrArg₂ TensorShape.tensor hX hY) (lift_binary_shape_heq (F := @TensorExpression.swap k P.signature) hX hY) (lift_binary_shape_heq (F := @TensorExpression.swap k P.signature) hY hX)) (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) (congrArg₂ TensorShape.tensor hX hY))

/-- Reconstruct associator-then-inverse cancellation with the original tensor bracketing.
Equation support supplies all three shape preimages, allowing restriction to retain the
`.assocCancel` leaf tag. -/
private theorem structural_lift_assocCancel (U : Context P) X Y Z
    (h : lawSupport P (equation (.comp (.assoc X Y Z) (.assocInv X Y Z)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.assoc X Y Z) (.assocInv X Y Z)) (.id _)) ∧ StructuralEquation k U.selected.signature .assocCancel L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  refine ⟨equation (.comp (.assoc (unshape U.names X) (unshape U.names Y) (unshape U.names Z)) (.assocInv (unshape U.names X) (unshape U.names Y) (unshape U.names Z))) (.id (.tensor (.tensor (unshape U.names X) (unshape U.names Y)) (unshape U.names Z))), ?_, .assocCancel (unshape U.names X) (unshape U.names Y) (unshape U.names Z)⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hY) hZ) (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hY) hZ)
    (lift_binary_heq (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hY) hZ) (congrArg₂ TensorShape.tensor hX (congrArg₂ TensorShape.tensor hY hZ)) (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hY) hZ) (lift_ternary_shape_heq (F := @TensorExpression.assoc k P.signature) hX hY hZ) (lift_ternary_shape_heq (F := @TensorExpression.assocInv k P.signature) hX hY hZ)) (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hY) hZ))

/-- Reconstruct inverse-then-associator cancellation at the opposite tensor bracketing.
Complete support determines its shape parameters, so this reverse cancellation leaf is
retained distinctly. -/
private theorem structural_lift_assocCancelRev (U : Context P) X Y Z
    (h : lawSupport P (equation (.comp (.assocInv X Y Z) (.assoc X Y Z)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.assocInv X Y Z) (.assoc X Y Z)) (.id _)) ∧ StructuralEquation k U.selected.signature .assocCancelRev L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  refine ⟨equation (.comp (.assocInv (unshape U.names X) (unshape U.names Y) (unshape U.names Z)) (.assoc (unshape U.names X) (unshape U.names Y) (unshape U.names Z))) (.id (.tensor (unshape U.names X) (.tensor (unshape U.names Y) (unshape U.names Z)))), ?_, .assocCancelRev (unshape U.names X) (unshape U.names Y) (unshape U.names Z)⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX (congrArg₂ TensorShape.tensor hY hZ)) (congrArg₂ TensorShape.tensor hX (congrArg₂ TensorShape.tensor hY hZ))
    (lift_binary_heq (congrArg₂ TensorShape.tensor hX (congrArg₂ TensorShape.tensor hY hZ)) (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hY) hZ) (congrArg₂ TensorShape.tensor hX (congrArg₂ TensorShape.tensor hY hZ)) (lift_ternary_shape_heq (F := @TensorExpression.assocInv k P.signature) hX hY hZ) (lift_ternary_shape_heq (F := @TensorExpression.assoc k P.signature) hX hY hZ)) (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) (congrArg₂ TensorShape.tensor hX (congrArg₂ TensorShape.tensor hY hZ)))

/-- Lift left-unitor-then-inverse cancellation using the retained nonunit shape. The
selected tree keeps this direction of the unit comparison and its original structural
tag. -/
private theorem structural_lift_leftCancel (U : Context P) X
    (h : lawSupport P (equation (.comp (.leftUnit X) (.leftUnitInv X)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.leftUnit X) (.leftUnitInv X)) (.id _)) ∧ StructuralEquation k U.selected.signature .leftCancel L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  refine ⟨equation (.comp (.leftUnit (unshape U.names X)) (.leftUnitInv (unshape U.names X))) (.id (.tensor .unit (unshape U.names X))), ?_, .leftCancel (unshape U.names X)⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor rfl hX) (congrArg₂ TensorShape.tensor rfl hX)
    (lift_binary_heq (congrArg₂ TensorShape.tensor rfl hX) hX (congrArg₂ TensorShape.tensor rfl hX) (lift_unary_shape_heq (F := @TensorExpression.leftUnit k P.signature) hX) (lift_unary_shape_heq (F := @TensorExpression.leftUnitInv k P.signature) hX)) (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) (congrArg₂ TensorShape.tensor rfl hX))

/-- Lift inverse-then-left-unitor cancellation, whose identity has the opposite boundary
from the forward leaf. Support closure supplies the shape needed to preserve this
selected direction. -/
private theorem structural_lift_leftCancelRev (U : Context P) X
    (h : lawSupport P (equation (.comp (.leftUnitInv X) (.leftUnit X)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.leftUnitInv X) (.leftUnit X)) (.id _)) ∧ StructuralEquation k U.selected.signature .leftCancelRev L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  refine ⟨equation (.comp (.leftUnitInv (unshape U.names X)) (.leftUnit (unshape U.names X))) (.id (unshape U.names X)), ?_, .leftCancelRev (unshape U.names X)⟩
  exact tensorLaw_ext_heq hX hX
    (lift_binary_heq hX (congrArg₂ TensorShape.tensor rfl hX) hX (lift_unary_shape_heq (F := @TensorExpression.leftUnitInv k P.signature) hX) (lift_unary_shape_heq (F := @TensorExpression.leftUnit k P.signature) hX)) (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) hX)

/-- Reconstruct right-unitor-then-inverse cancellation from its supported shape parameter.
This supplies the forward right-unit case of structural validity restriction without
altering its written equation. -/
private theorem structural_lift_rightCancel (U : Context P) X
    (h : lawSupport P (equation (.comp (.rightUnit X) (.rightUnitInv X)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.rightUnit X) (.rightUnitInv X)) (.id _)) ∧ StructuralEquation k U.selected.signature .rightCancel L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  refine ⟨equation (.comp (.rightUnit (unshape U.names X)) (.rightUnitInv (unshape U.names X))) (.id (.tensor (unshape U.names X) .unit)), ?_, .rightCancel (unshape U.names X)⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX rfl) (congrArg₂ TensorShape.tensor hX rfl)
    (lift_binary_heq (congrArg₂ TensorShape.tensor hX rfl) hX (congrArg₂ TensorShape.tensor hX rfl) (lift_unary_shape_heq (F := @TensorExpression.rightUnit k P.signature) hX) (lift_unary_shape_heq (F := @TensorExpression.rightUnitInv k P.signature) hX)) (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) (congrArg₂ TensorShape.tensor hX rfl))

/-- Reconstruct inverse-then-right-unitor cancellation on the retained shape. The reverse
rule tag and its identity boundary are preserved separately from forward right-unit
cancellation. -/
private theorem structural_lift_rightCancelRev (U : Context P) X
    (h : lawSupport P (equation (.comp (.rightUnitInv X) (.rightUnit X)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.rightUnitInv X) (.rightUnit X)) (.id _)) ∧ StructuralEquation k U.selected.signature .rightCancelRev L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  refine ⟨equation (.comp (.rightUnitInv (unshape U.names X)) (.rightUnit (unshape U.names X))) (.id (unshape U.names X)), ?_, .rightCancelRev (unshape U.names X)⟩
  exact tensorLaw_ext_heq hX hX
    (lift_binary_heq hX (congrArg₂ TensorShape.tensor hX rfl) hX (lift_unary_shape_heq (F := @TensorExpression.rightUnitInv k P.signature) hX) (lift_unary_shape_heq (F := @TensorExpression.rightUnit k P.signature) hX)) (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) hX)

/-- Rebuild empty-argument-then-inverse cancellation in any selected signature. Its shapes
have no sorts, so this structural restriction case requires no support premise. -/
private theorem structural_lift_emptyCancel (U : Context P) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp .emptyArguments .emptyArgumentsInv) (.id _)) ∧ StructuralEquation k U.selected.signature .emptyCancel L' := by
  exact ⟨_, rfl, .emptyCancel⟩

/-- Rebuild inverse-then-empty-argument cancellation with its original ordered empty-list
boundary. No declarations occur in the leaf, so the reverse rule is available in every
selected context. -/
private theorem structural_lift_emptyCancelRev (U : Context P) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp .emptyArgumentsInv .emptyArguments) (.id _)) ∧ StructuralEquation k U.selected.signature .emptyCancelRev L' := by
  exact ⟨_, rfl, .emptyCancelRev⟩

/-- Retain single-argument-then-inverse cancellation by lifting the sort exposed in equation
support. This keeps the comparison between a singleton ordered list and its sort as the
original leaf presents it. -/
private theorem structural_lift_singleCancel (U : Context P) s
    (h : lawSupport P (equation (.comp (.singleArgument s) (.singleArgumentInv s)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.singleArgument s) (.singleArgumentInv s)) (.id _)) ∧ StructuralEquation k U.selected.signature .singleCancel L' := by
  obtain ⟨s', hs⟩ := @h (Declaration.sort s) (by
    simp [lawSupport, equation, expressionSupport, shapeSorts])
  cases hs
  exact ⟨_, rfl, .singleCancel s'⟩

/-- Retain inverse-then-single-argument cancellation using the sort supplied by support
closure. The singleton-list identity and reverse structural tag remain distinct from the
forward case. -/
private theorem structural_lift_singleCancelRev (U : Context P) s
    (h : lawSupport P (equation (.comp (.singleArgumentInv s) (.singleArgument s)) (.id _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.singleArgumentInv s) (.singleArgument s)) (.id _)) ∧ StructuralEquation k U.selected.signature .singleCancelRev L' := by
  obtain ⟨s', hs⟩ := @h (Declaration.sort s) (by
    simp [lawSupport, equation, expressionSupport, shapeSorts])
  cases hs
  exact ⟨_, rfl, .singleCancelRev s'⟩

/-- Reconstruct additive commutativity from the two supported parallel programs. Their
canonical restricted boundaries agree, allowing the same structural leaf to survive
without quotienting the written sums. -/
private theorem structural_lift_addComm (U : Context P) (e f : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.add e f) (.add f e)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.add e f) (.add f e)) ∧ StructuralEquation k U.selected.signature .addComm L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  refine ⟨equation (.add e' f') (.add f' e'), ?_, .addComm e' f'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_add_heq hX hY h_e h_f) (lift_add_heq hX hY h_f h_e)

/-- Lift all three parallel programs while keeping both sum bracketings of an additive
associativity leaf. Equation support supplies the common boundaries used by the
restricted structural rule. -/
private theorem structural_lift_addAssoc (U : Context P) (e f g : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.add (.add e f) g) (.add e (.add f g))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.add (.add e f) g) (.add e (.add f g))) ∧ StructuralEquation k U.selected.signature .addAssoc L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  have hs_g : expressionSupport P g ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let g' := U.liftTerm g hs_g
  have h_g : HEq (g'.rename U.names.val) g := U.liftTerm_rename g hs_g
  refine ⟨equation (.add (.add e' f') g') (.add e' (.add f' g')), ?_, .addAssoc e' f' g'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_add_heq hX hY (lift_add_heq hX hY h_e h_f) h_g) (lift_add_heq hX hY h_e (lift_add_heq hX hY h_f h_g))

/-- Reconstruct the additive-zero leaf at the supported program's restricted source and
target. Retaining those boundaries is essential because the written zero program is
typed by them. -/
private theorem structural_lift_addZero (U : Context P) (e : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.add e (.zero _ _)) e) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.add e (.zero _ _)) e) ∧ StructuralEquation k U.selected.signature .addZero L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  refine ⟨equation (.add e' (.zero (unshape U.names X) (unshape U.names Y))) e', ?_, .addZero e'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_add_heq hX hY h_e (lift_binary_shape_heq (F := @TensorExpression.zero k P.signature) hX hY)) h_e

/-- Retain the scalar-unit structural leaf by lifting its supported program and keeping
coefficient one. The coefficient ring is unchanged by declaration-context restriction. -/
private theorem structural_lift_oneSmul (U : Context P) (e : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.smul 1 e) e) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.smul 1 e) e) ∧ StructuralEquation k U.selected.signature .oneSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  refine ⟨equation (.smul (1) e') e', ?_, .oneSmul e'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_smul_heq hX hY h_e (1)) h_e

/-- Reconstruct the product-versus-nested-scaling leaf using the same two coefficients and
the lifted program. Equation support supplies all program data, so restriction preserves
this selected scalar rule. -/
private theorem structural_lift_mulSmul (U : Context P) (a b : k) (e : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.smul (a*b) e) (.smul a (.smul b e))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.smul (a*b) e) (.smul a (.smul b e))) ∧ StructuralEquation k U.selected.signature .mulSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  refine ⟨equation (.smul (a*b) e') (.smul (a) (.smul (b) e')), ?_, .mulSmul a b e'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_smul_heq hX hY h_e (a*b)) (lift_smul_heq hX hY (lift_smul_heq hX hY h_e (b)) (a))

/-- Reflect the supplied `SameWiring` comparison through the context inclusion after lifting
both supported programs. This retains the selected wiring leaf itself, rather than
replacing it by an arbitrary structural derivation. -/
private theorem structural_lift_wiring (U : Context P) (e f : TensorExpression k P.signature X Y) (hw : SameWiring e f)
    (h : lawSupport P (equation e f) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation e f) ∧ StructuralEquation k U.selected.signature .wiring L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (fun s hs => h (Or.inl
      (expression_boundary_support e ⟨s, Or.inl hs, rfl⟩)))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (fun s hs => h (Or.inl
      (expression_boundary_support e ⟨s, Or.inr hs, rfl⟩)))
  have he : expressionSupport P e ⊆ U.kept := fun _ hx => h (Or.inl hx)
  have hf : expressionSupport P f ⊆ U.kept := fun _ hx => h (Or.inr hx)
  let e' := U.liftTerm e he
  let f' := U.liftTerm f hf
  have he' := U.liftTerm_rename e he
  have hf' := U.liftTerm_rename f hf
  have hw' : SameWiring (e'.rename U.names.val) (f'.rename U.names.val) :=
    sameWiring_heq hX.symm hY.symm he'.symm hf'.symm hw
  refine ⟨equation e' f', tensorLaw_ext_heq hX hY he' hf', ?_⟩
  exact .wiring e' f' (sameWiring_of_rename U.names.val hw')

/-- Lift distribution of composition over a sum in its first program. Full equation support
retains the shared intermediate shape, enabling the same linearity leaf over the
selected signature. -/
private theorem structural_lift_leftLinearAdd (U : Context P) (e f : TensorExpression k P.signature X Y) (g : TensorExpression k P.signature Y Z)
    (h : lawSupport P (equation (.comp (.add e f) g) (.add (.comp e g) (.comp f g))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.add e f) g) (.add (.comp e g) (.comp f g))) ∧ StructuralEquation k U.selected.signature .leftLinearAdd L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  have hs_g : expressionSupport P g ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let g' := U.liftTerm g hs_g
  have h_g : HEq (g'.rename U.names.val) g := U.liftTerm_rename g hs_g
  refine ⟨equation (.comp (.add e' f') g') (.add (.comp e' g') (.comp f' g')), ?_, .leftLinearAdd e' f' g'⟩
  exact tensorLaw_ext_heq hX hZ
    (lift_binary_heq hX hY hZ (lift_add_heq hX hY h_e h_f) h_g) (lift_add_heq hX hZ (lift_binary_heq hX hY hZ h_e h_g) (lift_binary_heq hX hY hZ h_f h_g))

/-- Lift distribution of composition over a sum in its second program. Canonical term lifts
align the repeated first program and intermediate boundary while preserving the original
rule tag. -/
private theorem structural_lift_rightLinearAdd (U : Context P) (e : TensorExpression k P.signature X Y) (f g : TensorExpression k P.signature Y Z)
    (h : lawSupport P (equation (.comp e (.add f g)) (.add (.comp e f) (.comp e g))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp e (.add f g)) (.add (.comp e f) (.comp e g))) ∧ StructuralEquation k U.selected.signature .rightLinearAdd L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  have hs_g : expressionSupport P g ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let g' := U.liftTerm g hs_g
  have h_g : HEq (g'.rename U.names.val) g := U.liftTerm_rename g hs_g
  refine ⟨equation (.comp e' (.add f' g')) (.add (.comp e' f') (.comp e' g')), ?_, .rightLinearAdd e' f' g'⟩
  exact tensorLaw_ext_heq hX hZ
    (lift_binary_heq hX hY hZ h_e (lift_add_heq hY hZ h_f h_g)) (lift_add_heq hX hZ (lift_binary_heq hX hY hZ h_e h_f) (lift_binary_heq hX hY hZ h_e h_g))

/-- Rebuild the composition-linearity leaf with a scaled first program. The original
coefficient is retained, and equation support supplies the programs and the common
composition boundary. -/
private theorem structural_lift_leftLinearSmul (U : Context P) (a : k) (e : TensorExpression k P.signature X Y) (f : TensorExpression k P.signature Y Z)
    (h : lawSupport P (equation (.comp (.smul a e) f) (.smul a (.comp e f))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.smul a e) f) (.smul a (.comp e f))) ∧ StructuralEquation k U.selected.signature .leftLinearSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  refine ⟨equation (.comp (.smul (a) e') f') (.smul (a) (.comp e' f')), ?_, .leftLinearSmul a e' f'⟩
  exact tensorLaw_ext_heq hX hZ
    (lift_binary_heq hX hY hZ (lift_smul_heq hX hY h_e (a)) h_f) (lift_smul_heq hX hZ (lift_binary_heq hX hY hZ h_e h_f) (a))

/-- Rebuild the composition-linearity leaf with a scaled second program. Support closure
aligns its intermediate type and retains the coefficient, so this selected rule remains
a single valid leaf. -/
private theorem structural_lift_rightLinearSmul (U : Context P) (a : k) (e : TensorExpression k P.signature X Y) (f : TensorExpression k P.signature Y Z)
    (h : lawSupport P (equation (.comp e (.smul a f)) (.smul a (.comp e f))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp e (.smul a f)) (.smul a (.comp e f))) ∧ StructuralEquation k U.selected.signature .rightLinearSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  refine ⟨equation (.comp e' (.smul (a) f')) (.smul (a) (.comp e' f')), ?_, .rightLinearSmul a e' f'⟩
  exact tensorLaw_ext_heq hX hZ
    (lift_binary_heq hX hY hZ h_e (lift_smul_heq hY hZ h_f (a))) (lift_smul_heq hX hZ (lift_binary_heq hX hY hZ h_e h_f) (a))

/-- Lift tensor distribution over a sum in the left branch without exchanging tensor
factors. Equation support supplies both branch boundaries, preserving the ordered tensor
syntax of the structural leaf. -/
private theorem structural_lift_tensorLeftAdd (U : Context P) (e f : TensorExpression k P.signature X Y) (g : TensorExpression k P.signature X' Y')
    (h : lawSupport P (equation (.tensor (.add e f) g) (.add (.tensor e g) (.tensor f g))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.tensor (.add e f) g) (.add (.tensor e g) (.tensor f g))) ∧ StructuralEquation k U.selected.signature .tensorLeftAdd L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX' : (unshape U.names X').rename U.names.val.onSort = X' :=
    unshape_forward U.names X' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY' : (unshape U.names Y').rename U.names.val.onSort = Y' :=
    unshape_forward U.names Y' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  have hs_g : expressionSupport P g ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let g' := U.liftTerm g hs_g
  have h_g : HEq (g'.rename U.names.val) g := U.liftTerm_rename g hs_g
  refine ⟨equation (.tensor (.add e' f') g') (.add (.tensor e' g') (.tensor f' g')), ?_, .tensorLeftAdd e' f' g'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY')
    (lift_tensor_heq hX hY hX' hY' (lift_add_heq hX hY h_e h_f) h_g) (lift_add_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY') (lift_tensor_heq hX hY hX' hY' h_e h_g) (lift_tensor_heq hX hY hX' hY' h_f h_g))

/-- Lift tensor distribution over a sum in the right branch while keeping the left branch
fixed. The four boundary preimages obtained from support preserve the original factor
order. -/
private theorem structural_lift_tensorRightAdd (U : Context P) (e : TensorExpression k P.signature X Y) (f g : TensorExpression k P.signature X' Y')
    (h : lawSupport P (equation (.tensor e (.add f g)) (.add (.tensor e f) (.tensor e g))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.tensor e (.add f g)) (.add (.tensor e f) (.tensor e g))) ∧ StructuralEquation k U.selected.signature .tensorRightAdd L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX' : (unshape U.names X').rename U.names.val.onSort = X' :=
    unshape_forward U.names X' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY' : (unshape U.names Y').rename U.names.val.onSort = Y' :=
    unshape_forward U.names Y' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  have hs_g : expressionSupport P g ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let g' := U.liftTerm g hs_g
  have h_g : HEq (g'.rename U.names.val) g := U.liftTerm_rename g hs_g
  refine ⟨equation (.tensor e' (.add f' g')) (.add (.tensor e' f') (.tensor e' g')), ?_, .tensorRightAdd e' f' g'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY')
    (lift_tensor_heq hX hY hX' hY' h_e (lift_add_heq hX' hY' h_f h_g)) (lift_add_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY') (lift_tensor_heq hX hY hX' hY' h_e h_f) (lift_tensor_heq hX hY hX' hY' h_e h_g))

/-- Reconstruct the leaf moving a scalar from the left tensor factor to the whole tensor.
The same coefficient and supported branch programs give the identical equation after
reembedding. -/
private theorem structural_lift_tensorLeftSmul (U : Context P) (a : k) (e : TensorExpression k P.signature X Y) (f : TensorExpression k P.signature X' Y')
    (h : lawSupport P (equation (.tensor (.smul a e) f) (.smul a (.tensor e f))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.tensor (.smul a e) f) (.smul a (.tensor e f))) ∧ StructuralEquation k U.selected.signature .tensorLeftSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX' : (unshape U.names X').rename U.names.val.onSort = X' :=
    unshape_forward U.names X' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY' : (unshape U.names Y').rename U.names.val.onSort = Y' :=
    unshape_forward U.names Y' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  refine ⟨equation (.tensor (.smul (a) e') f') (.smul (a) (.tensor e' f')), ?_, .tensorLeftSmul a e' f'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY')
    (lift_tensor_heq hX hY hX' hY' (lift_smul_heq hX hY h_e (a)) h_f) (lift_smul_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY') (lift_tensor_heq hX hY hX' hY' h_e h_f) (a))

/-- Reconstruct the leaf moving a scalar from the right tensor factor to the whole tensor.
Context closure retains both branches and their order, so the original right-scaling tag
remains valid. -/
private theorem structural_lift_tensorRightSmul (U : Context P) (a : k) (e : TensorExpression k P.signature X Y) (f : TensorExpression k P.signature X' Y')
    (h : lawSupport P (equation (.tensor e (.smul a f)) (.smul a (.tensor e f))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.tensor e (.smul a f)) (.smul a (.tensor e f))) ∧ StructuralEquation k U.selected.signature .tensorRightSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX' : (unshape U.names X').rename U.names.val.onSort = X' :=
    unshape_forward U.names X' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY' : (unshape U.names Y').rename U.names.val.onSort = Y' :=
    unshape_forward U.names Y' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  refine ⟨equation (.tensor e' (.smul (a) f')) (.smul (a) (.tensor e' f')), ?_, .tensorRightSmul a e' f'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY')
    (lift_tensor_heq hX hY hX' hY' h_e (lift_smul_heq hX' hY' h_f (a))) (lift_smul_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY') (lift_tensor_heq hX hY hX' hY' h_e h_f) (a))

/-- Lift all four programs of the tensor-composition interchange leaf with their
intermediate types. Complete support keeps both branches composable, preserving the two
written arrangements and the selected interchange rule. -/
private theorem structural_lift_interchange (U : Context P) (a : TensorExpression k P.signature X Y) (b : TensorExpression k P.signature Y Z)
      (c : TensorExpression k P.signature X' Y') (d : TensorExpression k P.signature Y' Z')
    (h : lawSupport P (equation (.comp (.tensor a c) (.tensor b d)) (.tensor (.comp a b) (.comp c d))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.tensor a c) (.tensor b d)) (.tensor (.comp a b) (.comp c d))) ∧ StructuralEquation k U.selected.signature .interchange L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hZ : (unshape U.names Z).rename U.names.val.onSort = Z :=
    unshape_forward U.names Z (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX' : (unshape U.names X').rename U.names.val.onSort = X' :=
    unshape_forward U.names X' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY' : (unshape U.names Y').rename U.names.val.onSort = Y' :=
    unshape_forward U.names Y' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hZ' : (unshape U.names Z').rename U.names.val.onSort = Z' :=
    unshape_forward U.names Z' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_a : expressionSupport P a ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let a' := U.liftTerm a hs_a
  have h_a : HEq (a'.rename U.names.val) a := U.liftTerm_rename a hs_a
  have hs_b : expressionSupport P b ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let b' := U.liftTerm b hs_b
  have h_b : HEq (b'.rename U.names.val) b := U.liftTerm_rename b hs_b
  have hs_c : expressionSupport P c ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let c' := U.liftTerm c hs_c
  have h_c : HEq (c'.rename U.names.val) c := U.liftTerm_rename c hs_c
  have hs_d : expressionSupport P d ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let d' := U.liftTerm d hs_d
  have h_d : HEq (d'.rename U.names.val) d := U.liftTerm_rename d hs_d
  refine ⟨equation (.comp (.tensor a' c') (.tensor b' d')) (.tensor (.comp a' b') (.comp c' d')), ?_, .interchange a' b' c' d'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hZ hZ')
    (lift_binary_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY') (congrArg₂ TensorShape.tensor hZ hZ') (lift_tensor_heq hX hY hX' hY' h_a h_c) (lift_tensor_heq hY hZ hY' hZ' h_b h_d)) (lift_tensor_heq hX hZ hX' hZ' (lift_binary_heq hX hY hZ h_a h_b) (lift_binary_heq hX' hY' hZ' h_c h_d))

/-- Rebuild swap naturality from the supported pair of programs and their four boundaries.
The explicit swaps and reversed factor order on one side are reconstructed as written in
the selected leaf. -/
private theorem structural_lift_swapNaturality (U : Context P) (a : TensorExpression k P.signature X Y) (b : TensorExpression k P.signature X' Y')
    (h : lawSupport P (equation (.comp (.tensor a b) (.swap _ _)) (.comp (.swap _ _) (.tensor b a))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.tensor a b) (.swap _ _)) (.comp (.swap _ _) (.tensor b a))) ∧ StructuralEquation k U.selected.signature .swapNaturality L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX' : (unshape U.names X').rename U.names.val.onSort = X' :=
    unshape_forward U.names X' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY' : (unshape U.names Y').rename U.names.val.onSort = Y' :=
    unshape_forward U.names Y' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_a : expressionSupport P a ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let a' := U.liftTerm a hs_a
  have h_a : HEq (a'.rename U.names.val) a := U.liftTerm_rename a hs_a
  have hs_b : expressionSupport P b ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let b' := U.liftTerm b hs_b
  have h_b : HEq (b'.rename U.names.val) b := U.liftTerm_rename b hs_b
  refine ⟨equation (.comp (.tensor a' b') (.swap (unshape U.names Y) (unshape U.names Y'))) (.comp (.swap (unshape U.names X) (unshape U.names X')) (.tensor b' a')), ?_, .swapNaturality a' b'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY' hY)
    (lift_binary_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY') (congrArg₂ TensorShape.tensor hY' hY) (lift_tensor_heq hX hY hX' hY' h_a h_b) (lift_binary_shape_heq (F := @TensorExpression.swap k P.signature) hY hY')) (lift_binary_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hX' hX) (congrArg₂ TensorShape.tensor hY' hY) (lift_binary_shape_heq (F := @TensorExpression.swap k P.signature) hX hX') (lift_tensor_heq hX' hY' hX hY h_b h_a))

/-- Rebuild associator naturality using the three supported programs and their boundary
shapes. Retaining these data preserves both tensor bracketings and the explicit
associator nodes of the original leaf. -/
private theorem structural_lift_assocNaturality (U : Context P) (a : TensorExpression k P.signature X Y) (b : TensorExpression k P.signature X' Y')
      (c : TensorExpression k P.signature X'' Y'')
    (h : lawSupport P (equation (.comp (.tensor (.tensor a b) c) (.assoc _ _ _))
          (.comp (.assoc _ _ _) (.tensor a (.tensor b c)))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.tensor (.tensor a b) c) (.assoc _ _ _))
          (.comp (.assoc _ _ _) (.tensor a (.tensor b c)))) ∧ StructuralEquation k U.selected.signature .assocNaturality L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX' : (unshape U.names X').rename U.names.val.onSort = X' :=
    unshape_forward U.names X' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY' : (unshape U.names Y').rename U.names.val.onSort = Y' :=
    unshape_forward U.names Y' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hX'' : (unshape U.names X'').rename U.names.val.onSort = X'' :=
    unshape_forward U.names X'' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY'' : (unshape U.names Y'').rename U.names.val.onSort = Y'' :=
    unshape_forward U.names Y'' (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_a : expressionSupport P a ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let a' := U.liftTerm a hs_a
  have h_a : HEq (a'.rename U.names.val) a := U.liftTerm_rename a hs_a
  have hs_b : expressionSupport P b ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let b' := U.liftTerm b hs_b
  have h_b : HEq (b'.rename U.names.val) b := U.liftTerm_rename b hs_b
  have hs_c : expressionSupport P c ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let c' := U.liftTerm c hs_c
  have h_c : HEq (c'.rename U.names.val) c := U.liftTerm_rename c hs_c
  refine ⟨equation (.comp (.tensor (.tensor a' b') c') (.assoc (unshape U.names Y) (unshape U.names Y') (unshape U.names Y''))) (.comp (.assoc (unshape U.names X) (unshape U.names X') (unshape U.names X'')) (.tensor a' (.tensor b' c'))), ?_, .assocNaturality a' b' c'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hX') hX'') (congrArg₂ TensorShape.tensor hY (congrArg₂ TensorShape.tensor hY' hY''))
    (lift_binary_heq (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hX') hX'') (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hY hY') hY'') (congrArg₂ TensorShape.tensor hY (congrArg₂ TensorShape.tensor hY' hY'')) (lift_tensor_heq (congrArg₂ TensorShape.tensor hX hX') (congrArg₂ TensorShape.tensor hY hY') hX'' hY'' (lift_tensor_heq hX hY hX' hY' h_a h_b) h_c) (lift_ternary_shape_heq (F := @TensorExpression.assoc k P.signature) hY hY' hY'')) (lift_binary_heq (congrArg₂ TensorShape.tensor (congrArg₂ TensorShape.tensor hX hX') hX'') (congrArg₂ TensorShape.tensor hX (congrArg₂ TensorShape.tensor hX' hX'')) (congrArg₂ TensorShape.tensor hY (congrArg₂ TensorShape.tensor hY' hY'')) (lift_ternary_shape_heq (F := @TensorExpression.assoc k P.signature) hX hX' hX'') (lift_tensor_heq hX hY (congrArg₂ TensorShape.tensor hX' hX'') (congrArg₂ TensorShape.tensor hY' hY'') h_a (lift_tensor_heq hX' hY' hX'' hY'' h_b h_c)))

/-- Lift the left-unitor naturality leaf for a supported program. The unit factor needs no
declaration, while support retains the program boundaries that type the two unitor
occurrences. -/
private theorem structural_lift_unitNaturality (U : Context P) (a : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.comp (.tensor (.id .unit) a) (.leftUnit _))
        (.comp (.leftUnit _) a)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.comp (.tensor (.id .unit) a) (.leftUnit _))
        (.comp (.leftUnit _) a)) ∧ StructuralEquation k U.selected.signature .unitNaturality L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, shapeSorts, hs]))
  have hs_a : expressionSupport P a ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let a' := U.liftTerm a hs_a
  have h_a : HEq (a'.rename U.names.val) a := U.liftTerm_rename a hs_a
  refine ⟨equation (.comp (.tensor (.id .unit) a') (.leftUnit (unshape U.names Y))) (.comp (.leftUnit (unshape U.names X)) a'), ?_, .unitNaturality a'⟩
  exact tensorLaw_ext_heq (congrArg₂ TensorShape.tensor rfl hX) hY
    (lift_binary_heq (congrArg₂ TensorShape.tensor rfl hX) (congrArg₂ TensorShape.tensor rfl hY) hY (lift_tensor_heq rfl rfl hX hY (lift_unary_shape_heq (F := @TensorExpression.id k P.signature) rfl) h_a) (lift_unary_shape_heq (F := @TensorExpression.leftUnit k P.signature) hY)) (lift_binary_heq (congrArg₂ TensorShape.tensor rfl hX) hX hY (lift_unary_shape_heq (F := @TensorExpression.leftUnit k P.signature) hX) h_a)

/-- Reconstruct scalar distribution over a sum from its two supported parallel programs. The
coefficient is unchanged and the common restricted boundaries keep the original
structural tag valid. -/
private theorem structural_lift_smulAdd (U : Context P) (a : k) (e f : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.smul a (.add e f)) (.add (.smul a e) (.smul a f))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.smul a (.add e f)) (.add (.smul a e) (.smul a f))) ∧ StructuralEquation k U.selected.signature .smulAdd L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  have hs_f : expressionSupport P f ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let f' := U.liftTerm f hs_f
  have h_f : HEq (f'.rename U.names.val) f := U.liftTerm_rename f hs_f
  refine ⟨equation (.smul (a) (.add e' f')) (.add (.smul (a) e') (.smul (a) f')), ?_, .smulAdd a e' f'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_smul_heq hX hY (lift_add_heq hX hY h_e h_f) (a)) (lift_add_heq hX hY (lift_smul_heq hX hY h_e (a)) (lift_smul_heq hX hY h_f (a)))

/-- Retain distribution of a coefficient sum on a supported program, using the same two
coefficients. This scalar leaf needs no new declarations beyond those exposed by its
equation support. -/
private theorem structural_lift_addSmul (U : Context P) (a b : k) (e : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.smul (a+b) e) (.add (.smul a e) (.smul b e))) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.smul (a+b) e) (.add (.smul a e) (.smul b e))) ∧ StructuralEquation k U.selected.signature .addSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  refine ⟨equation (.smul (a+b) e') (.add (.smul (a) e') (.smul (b) e')), ?_, .addSmul a b e'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_smul_heq hX hY h_e (a+b)) (lift_add_heq hX hY (lift_smul_heq hX hY h_e (a)) (lift_smul_heq hX hY h_e (b)))

/-- Rebuild the zero-scalar leaf at the supported program's canonical boundaries. Those
retained shapes also type the zero expression on the other side, preserving the original
structural inference. -/
private theorem structural_lift_zeroSmul (U : Context P) (e : TensorExpression k P.signature X Y)
    (h : lawSupport P (equation (.smul 0 e) (.zero _ _)) ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = (equation (.smul 0 e) (.zero _ _)) ∧ StructuralEquation k U.selected.signature .zeroSmul L' := by
  have hX : (unshape U.names X).rename U.names.val.onSort = X :=
    unshape_forward U.names X (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hY : (unshape U.names Y).rename U.names.val.onSort = Y :=
    unshape_forward U.names Y (by
      intro s hs
      exact @h (Declaration.sort s) (by
        simp [lawSupport, equation, expressionSupport, hs]))
  have hs_e : expressionSupport P e ⊆ U.kept := by
    intro x hx
    apply h
    simp only [lawSupport, equation, expressionSupport, Set.mem_union] at hx ⊢
    aesop
  let e' := U.liftTerm e hs_e
  have h_e : HEq (e'.rename U.names.val) e := U.liftTerm_rename e hs_e
  refine ⟨equation (.smul (0) e') (.zero (unshape U.names X) (unshape U.names Y)), ?_, .zeroSmul e'⟩
  exact tensorLaw_ext_heq hX hY
    (lift_smul_heq hX hY h_e (0)) (lift_binary_shape_heq (F := @TensorExpression.zero k P.signature) hX hY)

/-- Dispatch a checked structural leaf to its constructor-specific lift, preserving its rule
tag and written equation. The sole closure input is complete equation support; no
substitute derivation is chosen during restriction. -/
private theorem structural_lift_exists (U : Context P) {r : TensorRule}
    {L : TensorLaw k P.signature} (checked : StructuralEquation k P.signature r L)
    (h : lawSupport P L ⊆ U.kept) :
    ∃ L' : TensorLaw k U.selected.signature,
      L'.rename U.names.val = L ∧ StructuralEquation k U.selected.signature r L' := by
  cases checked with
  | idComp e => exact structural_lift_idComp U e h
  | compId e => exact structural_lift_compId U e h
  | assoc a b c => exact structural_lift_assoc U a b c h
  | swapSwap X Y => exact structural_lift_swapSwap U X Y h
  | assocCancel X Y Z => exact structural_lift_assocCancel U X Y Z h
  | assocCancelRev X Y Z => exact structural_lift_assocCancelRev U X Y Z h
  | leftCancel X => exact structural_lift_leftCancel U X h
  | leftCancelRev X => exact structural_lift_leftCancelRev U X h
  | rightCancel X => exact structural_lift_rightCancel U X h
  | rightCancelRev X => exact structural_lift_rightCancelRev U X h
  | emptyCancel  => exact structural_lift_emptyCancel U
  | emptyCancelRev  => exact structural_lift_emptyCancelRev U
  | singleCancel s => exact structural_lift_singleCancel U s h
  | singleCancelRev s => exact structural_lift_singleCancelRev U s h
  | addComm e f => exact structural_lift_addComm U e f h
  | addAssoc e f g => exact structural_lift_addAssoc U e f g h
  | addZero e => exact structural_lift_addZero U e h
  | oneSmul e => exact structural_lift_oneSmul U e h
  | mulSmul a b e => exact structural_lift_mulSmul U a b e h
  | wiring e f hw => exact structural_lift_wiring U e f hw h
  | leftLinearAdd e f g => exact structural_lift_leftLinearAdd U e f g h
  | rightLinearAdd e f g => exact structural_lift_rightLinearAdd U e f g h
  | leftLinearSmul a e f => exact structural_lift_leftLinearSmul U a e f h
  | rightLinearSmul a e f => exact structural_lift_rightLinearSmul U a e f h
  | tensorLeftAdd e f g => exact structural_lift_tensorLeftAdd U e f g h
  | tensorRightAdd e f g => exact structural_lift_tensorRightAdd U e f g h
  | tensorLeftSmul a e f => exact structural_lift_tensorLeftSmul U a e f h
  | tensorRightSmul a e f => exact structural_lift_tensorRightSmul U a e f h
  | interchange a b c d => exact structural_lift_interchange U a b c d h
  | swapNaturality a b => exact structural_lift_swapNaturality U a b h
  | assocNaturality a b c => exact structural_lift_assocNaturality U a b c h
  | unitNaturality a => exact structural_lift_unitNaturality U a h
  | smulAdd a e f => exact structural_lift_smulAdd U a e f h
  | addSmul a b e => exact structural_lift_addSmul U a b e h
  | zeroSmul e => exact structural_lift_zeroSmul U e h

/-- Follow the original tree node by node. No new proof search occurs on restriction. -/
def ProofTree.restrict (U : Context P) : (d : ProofTree P) → d.support ⊆ U.kept → ProofTree U.selected
  | .required l, h =>
    .required (Classical.choose (show ∃ n, U.lawName n = l from h (by left; rfl)))
  | .leaf r e, h => .leaf r (U.liftEquation e h)
  | .unary r e d, h => .unary r (U.liftEquation e (fun _ hx => h (Or.inl hx)))
      (d.restrict U (fun _ hx => h (Or.inr hx)))
  | .binary r e d g, h => .binary r (U.liftEquation e (fun _ hx => h (Or.inl (Or.inl hx))))
      (d.restrict U (fun _ hx => h (Or.inl (Or.inr hx))))
      (g.restrict U (fun _ hx => h (Or.inr hx)))

omit [CommRing k] in
/-- Restricting and then reembedding fixes every inference tag, equation and Law name. -/
theorem ProofTree.reembed_restrict (U : Context P) (d : ProofTree P) (h : d.support ⊆ U.kept) :
    (d.restrict U h).translate (fun l => .required (U.lawName l)) (fun e => e.rename U.names.val) = d := by
  induction d with
  | required l =>
      change ProofTree.required (U.lawName (Classical.choose _)) = ProofTree.required l
      exact congrArg ProofTree.required (Classical.choose_spec
        (show ∃ n, U.lawName n = l from h (by left; rfl)))
  | leaf r e =>
      exact congrArg (ProofTree.leaf r) (U.liftEquation_rename e h)
  | unary r e d ih =>
      simp only [ProofTree.restrict, ProofTree.translate]
      rw [U.liftEquation_rename, ih]
  | binary r e d g ihd ihg =>
      simp only [ProofTree.restrict, ProofTree.translate]
      rw [U.liftEquation_rename, ihd, ihg]

omit [CommRing k] in
/-- Extract the reembedding equalities for the canonical boundaries of a supported term
lift. These equalities align typed constructors when proving that lifting commutes with
inference operations. -/
private theorem Context.liftTerm_shapes (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e : TensorExpression k P.signature X Y)
    (h : expressionSupport P e ⊆ U.kept) :
    (unshape U.names X).rename U.names.val.onSort = X ∧
      (unshape U.names Y).rename U.names.val.onSort = Y := by
  constructor
  · apply unshape_forward
    intro s hs
    exact h (expression_boundary_support e ⟨s, Or.inl hs, rfl⟩)
  · apply unshape_forward
    intro s hs
    exact h (expression_boundary_support e ⟨s, Or.inr hs, rfl⟩)

omit [CommRing k] in
/-- Identify the chosen equation lift with the equation between its two chosen term lifts.
Their support premises provide existence, and inclusion injectivity removes any
dependence on the separate choices. -/
private theorem Context.liftEquation_eq_terms (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e f : TensorExpression k P.signature X Y)
    (he : expressionSupport P e ⊆ U.kept) (hf : expressionSupport P f ⊆ U.kept)
    (hl : lawSupport P (equation e f) ⊆ U.kept) :
    U.liftEquation (equation e f) hl = equation (U.liftTerm e he) (U.liftTerm f hf) := by
  have hs := U.liftTerm_shapes e he
  exact law_rename_injective U.names ((U.liftEquation_rename _ hl).trans
    (tensorLaw_ext_heq hs.1 hs.2 (U.liftTerm_rename e he) (U.liftTerm_rename f hf)).symm)

omit [CommRing k] in
/-- Supported composition lifts as the composition of the supported term lifts. Equality is
reflected from reembedding, ensuring the chosen lifts respect the intermediate shape
needed by validity restriction. -/
private theorem Context.liftTerm_comp (U : Context P)
    {X Y Z : TensorShape P.signature.SortType}
    (a : TensorExpression k P.signature X Y) (b : TensorExpression k P.signature Y Z)
    (h : expressionSupport P (.comp a b) ⊆ U.kept)
    (ha : expressionSupport P a ⊆ U.kept) (hb : expressionSupport P b ⊆ U.kept) :
    U.liftTerm (.comp a b) h = .comp (U.liftTerm a ha) (U.liftTerm b hb) := by
  have hs := U.liftTerm_shapes a ha
  have ht := U.liftTerm_shapes b hb
  apply eq_of_heq
  apply expression_rename_injective U.names rfl rfl
  exact (U.liftTerm_rename (.comp a b) h).trans
    (lift_binary_heq hs.1 hs.2 ht.2 (U.liftTerm_rename a ha) (U.liftTerm_rename b hb)).symm

omit [CommRing k] in
/-- Identify the lift of a tensor expression with the tensor of its component lifts.
Inclusion injectivity ensures the choices preserve the original ordered branches, as
required for the tensor inference case. -/
private theorem Context.liftTerm_tensor (U : Context P)
    {X Y Z W : TensorShape P.signature.SortType}
    (a : TensorExpression k P.signature X Y) (b : TensorExpression k P.signature Z W)
    (h : expressionSupport P (.tensor a b) ⊆ U.kept)
    (ha : expressionSupport P a ⊆ U.kept) (hb : expressionSupport P b ⊆ U.kept) :
    U.liftTerm (.tensor a b) h = .tensor (U.liftTerm a ha) (U.liftTerm b hb) := by
  have hs := U.liftTerm_shapes a ha
  have ht := U.liftTerm_shapes b hb
  apply eq_of_heq
  apply expression_rename_injective U.names rfl rfl
  exact (U.liftTerm_rename (.tensor a b) h).trans
    (lift_tensor_heq hs.1 hs.2 ht.1 ht.2 (U.liftTerm_rename a ha) (U.liftTerm_rename b hb)).symm

omit [CommRing k] in
/-- Identify the lift of a written sum with the sum of its two term lifts. Support for the
terms and sum supplies the fixed parallel boundaries used by the additive validity
constructor. -/
private theorem Context.liftTerm_add (U : Context P)
    {X Y : TensorShape P.signature.SortType} (a b : TensorExpression k P.signature X Y)
    (h : expressionSupport P (.add a b) ⊆ U.kept)
    (ha : expressionSupport P a ⊆ U.kept) (hb : expressionSupport P b ⊆ U.kept) :
    U.liftTerm (.add a b) h = .add (U.liftTerm a ha) (U.liftTerm b hb) := by
  have hs := U.liftTerm_shapes a ha
  apply eq_of_heq
  apply expression_rename_injective U.names rfl rfl
  exact (U.liftTerm_rename (.add a b) h).trans
    (lift_add_heq hs.1 hs.2 (U.liftTerm_rename a ha) (U.liftTerm_rename b hb)).symm

omit [CommRing k] in
/-- The chosen lift retains scalar multiplication with its original coefficient. This
compatibility follows by reembedding and supplies the scalar inference step of
restricted validity. -/
private theorem Context.liftTerm_smul (U : Context P)
    {X Y : TensorShape P.signature.SortType} (r : k) (a : TensorExpression k P.signature X Y)
    (h : expressionSupport P (.smul r a) ⊆ U.kept)
    (ha : expressionSupport P a ⊆ U.kept) :
    U.liftTerm (.smul r a) h = .smul r (U.liftTerm a ha) := by
  have hs := U.liftTerm_shapes a ha
  apply eq_of_heq
  apply expression_rename_injective U.names rfl rfl
  exact (U.liftTerm_rename (.smul r a) h).trans
    (lift_smul_heq hs.1 hs.2 (U.liftTerm_rename a ha) r).symm

/-- A checked tree contains the full support of its concluding equation. Validity
restriction uses this to derive closure of child conclusions from closure of the already
selected child trees. -/
private theorem Valid.lawSupport_subset {d : ProofTree P} {L : TensorLaw k P.signature}
    (checked : Valid P d L) : lawSupport P L ⊆ d.support := by
  cases checked <;> intro x hx <;> simp only [ProofTree.support, Set.mem_union]
  all_goals aesop

/-- Section 7.1 validity theorem for the nodewise restriction of a fixed selected
derivation. Checkedness and support containment preserve every inference, with explicit
equation closure typing the chosen lifted conclusion. -/
theorem Valid.restrict (U : Context P) {d : ProofTree P} {e : TensorLaw k P.signature}
    (checked : Valid P d e) (hd : d.support ⊆ U.kept) (he : lawSupport P e ⊆ U.kept) :
    Valid U.selected (d.restrict U hd) (U.liftEquation e he) := by
  revert hd he
  induction checked with
  | required l =>
      intro hd he
      let l' := Classical.choose (show ∃ n, U.lawName n = l from hd (by left; rfl))
      have hn : U.lawName l' = l := Classical.choose_spec
        (show ∃ n, U.lawName n = l from hd (by left; rfl))
      have hl : (U.selected.law l').rename U.names.val = P.law l :=
        (U.law_eq l').trans (congrArg P.law hn)
      have hEq := law_rename_injective U.names ((U.liftEquation_rename _ he).trans hl.symm)
      change Valid U.selected (.required l') _
      rw [hEq]
      exact .required l'
  | refl e =>
      intro hd he
      have hs : expressionSupport P e ⊆ U.kept := fun _ hx => he (Or.inl hx)
      have hEq := U.liftEquation_eq_terms e e hs hs he
      change Valid U.selected (.leaf .refl _) _
      rw [hEq]
      exact .refl _
  | structural hstruct =>
      intro hd he
      obtain ⟨L', hl, checked⟩ := structural_lift_exists U hstruct he
      have hEq := law_rename_injective U.names ((U.liftEquation_rename _ he).trans hl.symm)
      change Valid U.selected (.leaf _ _) _
      rw [hEq]
      exact .structural checked
  | symm checked ih =>
      rename_i e f
      intro hd he
      have hd' : _ ⊆ U.kept := fun _ hx => hd (Or.inr hx)
      have he' := checked.lawSupport_subset.trans hd'
      have hs_e : expressionSupport P e ⊆ U.kept := fun _ hx => he' (Or.inl hx)
      have hs_f : expressionSupport P f ⊆ U.kept := fun _ hx => he' (Or.inr hx)
      have ih' := ih hd' he'
      rw [U.liftEquation_eq_terms e f hs_e hs_f] at ih'
      have hEq := U.liftEquation_eq_terms f e hs_f hs_e he
      simp only [ProofTree.restrict]
      rw [hEq]
      exact .symm ih'
  | @trans _d _X _Y e f _t g checked₁ checked₂ ih₁ ih₂ =>
      intro hd he
      have hd₁ : _ ⊆ U.kept := fun _ hx => hd (Or.inl (Or.inr hx))
      have hd₂ : _ ⊆ U.kept := fun _ hx => hd (Or.inr hx)
      have he₁ := checked₁.lawSupport_subset.trans hd₁
      have he₂ := checked₂.lawSupport_subset.trans hd₂
      have hs_e : expressionSupport P e ⊆ U.kept := fun _ hx => he₁ (Or.inl hx)
      have hs_f : expressionSupport P f ⊆ U.kept := fun _ hx => he₁ (Or.inr hx)
      have hs_g : expressionSupport P g ⊆ U.kept := fun _ hx => he₂ (Or.inr hx)
      have i₁ := ih₁ hd₁ he₁
      have i₂ := ih₂ hd₂ he₂
      rw [U.liftEquation_eq_terms e f hs_e hs_f] at i₁
      rw [U.liftEquation_eq_terms f g hs_f hs_g] at i₂
      have hEq := U.liftEquation_eq_terms e g hs_e hs_g he
      simp only [ProofTree.restrict]
      rw [hEq]
      exact .trans i₁ i₂
  | @comp _d _X _Y e e' _t _Z f f' checked₁ checked₂ ih₁ ih₂ =>
      intro hd he
      have hd₁ : _ ⊆ U.kept := fun _ hx => hd (Or.inl (Or.inr hx))
      have hd₂ : _ ⊆ U.kept := fun _ hx => hd (Or.inr hx)
      have he₁ := checked₁.lawSupport_subset.trans hd₁
      have he₂ := checked₂.lawSupport_subset.trans hd₂
      have hs_e : expressionSupport P e ⊆ U.kept := fun _ hx => he₁ (Or.inl hx)
      have hs_e' : expressionSupport P e' ⊆ U.kept := fun _ hx => he₁ (Or.inr hx)
      have hs_f : expressionSupport P f ⊆ U.kept := fun _ hx => he₂ (Or.inl hx)
      have hs_f' : expressionSupport P f' ⊆ U.kept := fun _ hx => he₂ (Or.inr hx)
      have hs_left : expressionSupport P (.comp e f) ⊆ U.kept := fun _ hx => he (Or.inl hx)
      have hs_right : expressionSupport P (.comp e' f') ⊆ U.kept := fun _ hx => he (Or.inr hx)
      have i₁ := ih₁ hd₁ he₁
      have i₂ := ih₂ hd₂ he₂
      rw [U.liftEquation_eq_terms e e' hs_e hs_e'] at i₁
      rw [U.liftEquation_eq_terms f f' hs_f hs_f'] at i₂
      have hEq := U.liftEquation_eq_terms (.comp e f) (.comp e' f') hs_left hs_right he
      rw [U.liftTerm_comp e f hs_left hs_e hs_f,
        U.liftTerm_comp e' f' hs_right hs_e' hs_f'] at hEq
      simp only [ProofTree.restrict]
      rw [hEq]
      exact .comp i₁ i₂
  | @tensor _d _X _Y e e' _t _Z _W f f' checked₁ checked₂ ih₁ ih₂ =>
      intro hd he
      have hd₁ : _ ⊆ U.kept := fun _ hx => hd (Or.inl (Or.inr hx))
      have hd₂ : _ ⊆ U.kept := fun _ hx => hd (Or.inr hx)
      have he₁ := checked₁.lawSupport_subset.trans hd₁
      have he₂ := checked₂.lawSupport_subset.trans hd₂
      have hs_e : expressionSupport P e ⊆ U.kept := fun _ hx => he₁ (Or.inl hx)
      have hs_e' : expressionSupport P e' ⊆ U.kept := fun _ hx => he₁ (Or.inr hx)
      have hs_f : expressionSupport P f ⊆ U.kept := fun _ hx => he₂ (Or.inl hx)
      have hs_f' : expressionSupport P f' ⊆ U.kept := fun _ hx => he₂ (Or.inr hx)
      have hs_left : expressionSupport P (.tensor e f) ⊆ U.kept := fun _ hx => he (Or.inl hx)
      have hs_right : expressionSupport P (.tensor e' f') ⊆ U.kept := fun _ hx => he (Or.inr hx)
      have i₁ := ih₁ hd₁ he₁
      have i₂ := ih₂ hd₂ he₂
      rw [U.liftEquation_eq_terms e e' hs_e hs_e'] at i₁
      rw [U.liftEquation_eq_terms f f' hs_f hs_f'] at i₂
      have hEq := U.liftEquation_eq_terms (.tensor e f) (.tensor e' f') hs_left hs_right he
      rw [U.liftTerm_tensor e f hs_left hs_e hs_f,
        U.liftTerm_tensor e' f' hs_right hs_e' hs_f'] at hEq
      simp only [ProofTree.restrict]
      rw [hEq]
      exact .tensor i₁ i₂
  | @add _d _X _Y e e' _t f f' checked₁ checked₂ ih₁ ih₂ =>
      intro hd he
      have hd₁ : _ ⊆ U.kept := fun _ hx => hd (Or.inl (Or.inr hx))
      have hd₂ : _ ⊆ U.kept := fun _ hx => hd (Or.inr hx)
      have he₁ := checked₁.lawSupport_subset.trans hd₁
      have he₂ := checked₂.lawSupport_subset.trans hd₂
      have hs_e : expressionSupport P e ⊆ U.kept := fun _ hx => he₁ (Or.inl hx)
      have hs_e' : expressionSupport P e' ⊆ U.kept := fun _ hx => he₁ (Or.inr hx)
      have hs_f : expressionSupport P f ⊆ U.kept := fun _ hx => he₂ (Or.inl hx)
      have hs_f' : expressionSupport P f' ⊆ U.kept := fun _ hx => he₂ (Or.inr hx)
      have hs_left : expressionSupport P (.add e f) ⊆ U.kept := fun _ hx => he (Or.inl hx)
      have hs_right : expressionSupport P (.add e' f') ⊆ U.kept := fun _ hx => he (Or.inr hx)
      have i₁ := ih₁ hd₁ he₁
      have i₂ := ih₂ hd₂ he₂
      rw [U.liftEquation_eq_terms e e' hs_e hs_e'] at i₁
      rw [U.liftEquation_eq_terms f f' hs_f hs_f'] at i₂
      have hEq := U.liftEquation_eq_terms (.add e f) (.add e' f') hs_left hs_right he
      rw [U.liftTerm_add e f hs_left hs_e hs_f,
        U.liftTerm_add e' f' hs_right hs_e' hs_f'] at hEq
      simp only [ProofTree.restrict]
      rw [hEq]
      exact .add i₁ i₂
  | smul r checked ih =>
      rename_i e f
      intro hd he
      have hd' : _ ⊆ U.kept := fun _ hx => hd (Or.inr hx)
      have he' := checked.lawSupport_subset.trans hd'
      have hs_e : expressionSupport P e ⊆ U.kept := fun _ hx => he' (Or.inl hx)
      have hs_f : expressionSupport P f ⊆ U.kept := fun _ hx => he' (Or.inr hx)
      have hs_left : expressionSupport P (.smul r e) ⊆ U.kept := fun _ hx => he (Or.inl hx)
      have hs_right : expressionSupport P (.smul r f) ⊆ U.kept := fun _ hx => he (Or.inr hx)
      have ih' := ih hd' he'
      rw [U.liftEquation_eq_terms e f hs_e hs_f] at ih'
      have hEq := U.liftEquation_eq_terms (.smul r e) (.smul r f) hs_left hs_right he
      rw [U.liftTerm_smul r e hs_left hs_e, U.liftTerm_smul r f hs_right hs_f] at hEq
      simp only [ProofTree.restrict]
      rw [hEq]
      exact .smul r ih'


/-- Closure is tested on the original representative's primitive programs and on each
selected derivation for a retained Law. It has no restricted interpretation field. -/
structure Supported (i : Interpretation P Q) (U : Context P) (V : Context Q) : Prop where
  sorts : ∀ s, Declaration.sort (i.onSort (U.names.val.onSort s)) ∈ V.kept
  total : ∀ f, expressionSupport Q (i.total (U.names.val.onTotal f)) ⊆ V.kept
  quantity : ∀ q, expressionSupport Q (i.quantity (U.names.val.onQuantity q)) ⊆ V.kept
  laws : ∀ l, (i.lawProof (U.lawName l)).val.support ⊆ V.kept

omit [CommRing k] in
/-- Place a supported expression at specified boundary preimages rather than freshly chosen
ones. Injectivity aligns these with the existence construction, allowing primitive
replacement programs to use their required ordered arities. -/
private theorem expression_lift_with_shapes (U : Context P)
    {X Y : TensorShape P.signature.SortType} (e : TensorExpression k P.signature X Y)
    (h : expressionSupport P e ⊆ U.kept)
    (X' Y' : TensorShape U.selected.signature.SortType)
    (hX : X'.rename U.names.val.onSort = X) (hY : Y'.rename U.names.val.onSort = Y) :
    ∃ a : TensorExpression k U.selected.signature X' Y', HEq (a.rename U.names.val) e := by
  obtain ⟨A, B, a, hA, hB, ha⟩ := expression_lift_exists U e h
  have hAX : A = X' := shape_rename_injective U.names.property.1 (hA.trans hX.symm)
  have hBY : B = Y' := shape_rename_injective U.names.property.1 (hB.trans hY.symm)
  cases hAX
  cases hBY
  exact ⟨a, ha⟩

omit [CommRing k] in
/-- Auxiliary API for the selected declaration contexts of Section 7.1: substitutions
are equal when their sort maps and every typed primitive program agree. -/
theorem subst_ext_pointwise {S T : Signature.{u}} {i j : Substitution k S T}
    (hs : i.onSort = j.onSort) (ht : ∀ f, HEq (i.total f) (j.total f))
    (hq : ∀ q, HEq (i.quantity q) (j.quantity q)) : i = j := by
  cases i
  cases j
  cases hs
  have hT := funext (fun f => eq_of_heq (ht f))
  have hQ := funext (fun q => eq_of_heq (hq q))
  cases hT
  cases hQ
  rfl

omit [CommRing k] in
/-- Compute the boundary reembedding equalities for a primitive replacement under compatible
sort maps. The arity equality retains the ordered input list and output sort required to
lift the program into the target context. -/
private theorem program_shapes {S : Signature.{u}} (i : Substitution k P.signature Q.signature)
    (n : SignatureNames S P.signature) (V : Context Q)
    (g : S.SortType → V.selected.signature.SortType)
    (hg : ∀ s, V.names.val.onSort (g s) = i.onSort (n.onSort s))
    (a : Arity S.SortType) (b : Arity P.signature.SortType)
    (hab : (⟨a.inputs.map n.onSort, n.onSort a.output⟩ : Arity P.signature.SortType) = b) :
    (TensorShape.arguments (a.inputs.map g)).rename V.names.val.onSort =
      .arguments (b.inputs.map i.onSort) ∧
    (TensorShape.sort (g a.output)).rename V.names.val.onSort = .sort (i.onSort b.output) := by
  have hInputs : (a.inputs.map g).map V.names.val.onSort = b.inputs.map i.onSort := by
    calc
      _ = a.inputs.map (V.names.val.onSort ∘ g) := List.map_map
      _ = a.inputs.map (i.onSort ∘ n.onSort) := congrArg (fun f => a.inputs.map f) (funext hg)
      _ = (a.inputs.map n.onSort).map i.onSort := List.map_map.symm
      _ = _ := congrArg (List.map i.onSort) (congrArg Arity.inputs hab)
  exact ⟨congrArg TensorShape.arguments hInputs,
    congrArg TensorShape.sort ((hg a.output).trans (congrArg i.onSort (congrArg Arity.output hab)))⟩

omit [CommRing k] in
/-- Lift a supported primitive replacement at the exact arity induced by the selected source
and target sort maps. Arity compatibility and the pointwise sort square provide its
boundary preimages, rather than an independent arity assumption. -/
private theorem lift_program {S : Signature.{u}} (i : Substitution k P.signature Q.signature)
    (n : SignatureNames S P.signature) (V : Context Q)
    (g : S.SortType → V.selected.signature.SortType)
    (hg : ∀ s, V.names.val.onSort (g s) = i.onSort (n.onSort s))
    (a : Arity S.SortType) (b : Arity P.signature.SortType)
    (hab : (⟨a.inputs.map n.onSort, n.onSort a.output⟩ : Arity P.signature.SortType) = b)
    (e : TensorExpression k Q.signature (.arguments (b.inputs.map i.onSort)) (.sort (i.onSort b.output)))
    (he : expressionSupport Q e ⊆ V.kept) :
    ∃ a' : TensorExpression k V.selected.signature (.arguments (a.inputs.map g)) (.sort (g a.output)),
      HEq (a'.rename V.names.val) e := by
  have hInputs : (a.inputs.map g).map V.names.val.onSort = b.inputs.map i.onSort := by
    calc
      _ = a.inputs.map (V.names.val.onSort ∘ g) := List.map_map
      _ = a.inputs.map (i.onSort ∘ n.onSort) :=
        congrArg (fun f => a.inputs.map f) (funext hg)
      _ = (a.inputs.map n.onSort).map i.onSort := List.map_map.symm
      _ = _ := congrArg (List.map i.onSort) (congrArg Arity.inputs hab)
  have hOutput : V.names.val.onSort (g a.output) = i.onSort b.output :=
    (hg a.output).trans (congrArg i.onSort (congrArg Arity.output hab))
  exact expression_lift_with_shapes V e he _ _
    (congrArg TensorShape.arguments hInputs) (congrArg TensorShape.sort hOutput)

/-- All primitive replacements lift uniquely by the included sort and symbol names. -/
theorem restrictedPrograms_exists (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (h : Supported i U V) :
    ∃! j : Substitution k U.selected.signature V.selected.signature,
      (∀ s, V.names.val.onSort (j.onSort s) = i.onSort (U.names.val.onSort s)) ∧
      (∀ p, HEq ((j.total p).rename V.names.val) (i.total (U.names.val.onTotal p))) ∧
      (∀ q, HEq ((j.quantity q).rename V.names.val) (i.quantity (U.names.val.onQuantity q))) := by
  let g : U.selected.signature.SortType → V.selected.signature.SortType :=
    fun s => (h.sorts s).choose
  have hg : ∀ s, V.names.val.onSort (g s) = i.onSort (U.names.val.onSort s) :=
    fun s => (h.sorts s).choose_spec
  have ht (f : U.selected.signature.Total) :=
    lift_program i.toSubstitution U.names.val V g hg _ _ (U.names.val.totalArity f)
      (i.total (U.names.val.onTotal f)) (h.total f)
  have hq (q : U.selected.signature.Quantity) :=
    lift_program i.toSubstitution U.names.val V g hg _ _ (U.names.val.quantityArity q)
      (i.quantity (U.names.val.onQuantity q)) (h.quantity q)
  let j : Substitution k U.selected.signature V.selected.signature :=
    ⟨g, fun f => (ht f).choose, fun q => (hq q).choose⟩
  refine ⟨j, ⟨hg, (fun f => (ht f).choose_spec), (fun q => (hq q).choose_spec)⟩, ?_⟩
  intro j' hj'
  have hs : j'.onSort = j.onSort := by
    funext s
    exact V.names.property.1 ((hj'.1 s).trans (hg s).symm)
  apply subst_ext_pointwise hs
  · intro f
    have hp : HEq ((j'.total f).rename V.names.val) ((j.total f).rename V.names.val) :=
      (hj'.2.1 f).trans (ht f).choose_spec.symm
    exact expression_rename_injective V.names
      (congrArg (fun g => (TensorShape.arguments ((U.selected.signature.totalArity f).inputs.map g)).rename
        V.names.val.onSort) hs)
      (congrArg (fun g => (TensorShape.sort (g (U.selected.signature.totalArity f).output)).rename
        V.names.val.onSort) hs) hp
  · intro q
    have hp : HEq ((j'.quantity q).rename V.names.val) ((j.quantity q).rename V.names.val) :=
      (hj'.2.2 q).trans (hq q).choose_spec.symm
    exact expression_rename_injective V.names
      (congrArg (fun g => (TensorShape.arguments ((U.selected.signature.quantityArity q).inputs.map g)).rename
        V.names.val.onSort) hs)
      (congrArg (fun g => (TensorShape.sort (g (U.selected.signature.quantityArity q).output)).rename
        V.names.val.onSort) hs) hp

/-- Choose the unique substitution restricting a supported representative's primitive
programs. The support certificate retains sorts and complete replacement syntax,
yielding the substitution used by the restricted interpretation. -/
def restrictedPrograms (i : Interpretation P Q) (U : Context P) (V : Context Q) (h : Supported i U V) :
    Substitution k U.selected.signature V.selected.signature :=
  (restrictedPrograms_exists i U V h).exists.choose

omit [CommRing k] in
/-- Auxiliary API for the selected declaration contexts of Section 7.1: a total
primitive in a composite with declaration names is the original named replacement. -/
theorem comp_names_inner_total {A B C : Signature.{u}}
    (i : Substitution k B C) (n : SignatureNames A B) (f : A.Total) :
    HEq ((i.comp (.ofNames n)).total f) (i.total (n.onTotal f)) := by
  have hX := congrArg (fun a : Arity B.SortType => TensorShape.arguments a.inputs) (n.totalArity f)
  have hY := congrArg (fun a : Arity B.SortType => TensorShape.sort a.output) (n.totalArity f)
  have hn : HEq ((Substitution.ofNames (k := k) n).total f)
      (TensorExpression.total (R := k) (n.onTotal f)) := by
    simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
    rfl
  exact (substitution_comp_total_heq (.ofNames n) i f).trans
    (substitution_expression_heq i hX hY hn)

omit [CommRing k] in
/-- Auxiliary API for the selected declaration contexts of Section 7.1: a quantity
primitive in a composite with declaration names is the original named replacement. -/
theorem comp_names_inner_quantity {A B C : Signature.{u}}
    (i : Substitution k B C) (n : SignatureNames A B) (q : A.Quantity) :
    HEq ((i.comp (.ofNames n)).quantity q) (i.quantity (n.onQuantity q)) := by
  have hX := congrArg (fun a : Arity B.SortType => TensorShape.arguments a.inputs) (n.quantityArity q)
  have hY := congrArg (fun a : Arity B.SortType => TensorShape.sort a.output) (n.quantityArity q)
  have hn : HEq ((Substitution.ofNames (k := k) n).quantity q)
      (TensorExpression.quantity (R := k) (n.onQuantity q)) := by
    simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
    rfl
  exact (substitution_comp_quantity_heq (.ofNames n) i q).trans
    (substitution_expression_heq i hX hY hn)

/-- Auxiliary API for the selected declaration contexts of Section 7.1: the restricted
sort map and primitive programs reembed to the fixed original interpretation. -/
theorem restrictedPrograms_spec (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (h : Supported i U V) :
    (∀ s, V.names.val.onSort ((restrictedPrograms i U V h).onSort s) = i.onSort (U.names.val.onSort s)) ∧
    (∀ p, HEq (((restrictedPrograms i U V h).total p).rename V.names.val)
      (i.total (U.names.val.onTotal p))) ∧
    (∀ q, HEq (((restrictedPrograms i U V h).quantity q).rename V.names.val)
      (i.quantity (U.names.val.onQuantity q))) :=
  (restrictedPrograms_exists i U V h).exists.choose_spec

/-- Auxiliary API for the selected declaration contexts of Section 7.1: the actual
restricted substitution commutes with the two declaration inclusions. -/
theorem restrictedPrograms_square (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (h : Supported i U V) :
    i.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp (restrictedPrograms i U V h) := by
  have hs := restrictedPrograms_spec i U V h
  apply subst_ext_pointwise (funext (fun s => (hs.1 s).symm))
  · intro f
    have hLeft := comp_names_inner_total i.toSubstitution U.names.val f
    have hRight := (substitution_comp_total_heq (restrictedPrograms i U V h)
      (.ofNames V.names.val) f).trans
      (heq_of_eq (Substitution.ofNames_expression V.names.val ((restrictedPrograms i U V h).total f)))
    exact hLeft.trans ((hs.2.1 f).symm.trans hRight.symm)
  · intro q
    have hLeft := comp_names_inner_quantity i.toSubstitution U.names.val q
    have hRight := (substitution_comp_quantity_heq (restrictedPrograms i U V h)
      (.ofNames V.names.val) q).trans
      (heq_of_eq (Substitution.ofNames_expression V.names.val ((restrictedPrograms i U V h).quantity q)))
    exact hLeft.trans ((hs.2.2 q).symm.trans hRight.symm)

/-- The restricted substitution sends a retained Law to an equation reembedding to the
original interpreted Law. The context's named-Law equality and program square connect
the restricted proof tree to this exact conclusion. -/
private theorem restrictedPrograms_law (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (h : Supported i U V) (l : U.selected.LawName) :
    (((restrictedPrograms i U V h).equation (U.selected.law l)).rename V.names.val) =
      i.toSubstitution.equation (P.law (U.lawName l)) := by
  rw [← Substitution.ofNames_equation, substitution_equation_comp,
    ← restrictedPrograms_square i U V h, ← substitution_equation_comp,
    Substitution.ofNames_equation, U.law_eq]

/-- The complete restricted interpretation uses the original tree at each retained Law. -/
def restrictedInterpretation (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (h : Supported i U V) : Interpretation U.selected V.selected where
  toSubstitution := restrictedPrograms i U V h
  lawProof l := ⟨(i.lawProof (U.lawName l)).val.restrict V (h.laws l), by
    have hp := (i.lawProof (U.lawName l)).property
    have he : lawSupport Q (i.toSubstitution.equation (P.law (U.lawName l))) ⊆ V.kept :=
      fun _ hx => h.laws l (hp.lawSupport_subset hx)
    have hr := hp.restrict V (h.laws l) he
    have hEq := law_rename_injective V.names
      ((V.liftEquation_rename _ he).trans (restrictedPrograms_law i U V h l).symm)
    change Valid V.selected _ (V.liftEquation (i.toSubstitution.equation (P.law (U.lawName l))) he) at hr
    rw [hEq] at hr
    exact hr⟩

/-- A context square is obtained from support alone, and holds for every linear arrow. -/
theorem supported_context_square (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (h : Supported i U V) (R : Type u) [CommRing R] [Algebra k R] :
    pullback (i.toSubstitution.mapScalars (algebraMap k R)) ⋙ pullback (.ofNames U.names.val) =
      pullback (.ofNames V.names.val) ⋙
        pullback ((restrictedInterpretation i U V h).toSubstitution.mapScalars (algebraMap k R)) := by
  apply context_square
  change (i.toSubstitution.mapScalars (algebraMap k R)).comp (.ofNames U.names.val) =
    (Substitution.ofNames V.names.val).comp ((restrictedPrograms i U V h).mapScalars (algebraMap k R))
  rw [← mapScalars_names U.names.val (algebraMap k R), ← mapScalars_comp_subst,
    restrictedPrograms_square i U V h, mapScalars_comp_subst,
    mapScalars_names V.names.val (algebraMap k R)]

/-- Closure for representative, unit, and composition comparisons is checked
against the chosen derivations of each retained primitive. -/
structure ComparisonSupported {i j : Interpretation P Q} (w : ComparisonWitness i j)
    (U : Context P) (V : Context Q) : Prop where
  total : ∀ f, (w.total (U.names.val.onTotal f)).val.support ⊆ V.kept
  quantity : ∀ q, (w.quantity (U.names.val.onQuantity q)).val.support ⊆ V.kept

/-- A selected comparison forces the two supported restricted representatives to agree on
sorts. Injectivity of the target context inclusion reflects their original sort equality
into the smaller signature. -/
private theorem restricted_comparison_sorts {i j : Interpretation P Q}
    (w : ComparisonWitness i j) (U : Context P) (V : Context Q)
    (hi : Supported i U V) (hj : Supported j U V) :
    (restrictedInterpretation i U V hi).onSort = (restrictedInterpretation j U V hj).onSort := by
  funext s
  apply V.names.property.1
  exact ((restrictedPrograms_spec i U V hi).1 s).trans
    ((congrFun w.sorts (U.names.val.onSort s)).trans ((restrictedPrograms_spec j U V hj).1 s).symm)

omit [CommRing k] in
/-- Renaming is insensitive, up to heterogeneous equality, to transport along equality of a
program's sort map. This removes dependent boundary casts when comparing restricted and
original primitive equations. -/
private theorem rename_transport_program {A B C : Signature.{u}} (n : SignatureNames B C)
    (a : Arity A.SortType) {f g : A.SortType → B.SortType} (h : f = g)
    (e : TensorExpression k B (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    HEq ((h ▸ e).rename n) (e.rename n) := by
  cases h; rfl

omit [CommRing k] in
/-- Transport along equality of sort maps preserves the primitive program heterogeneously.
Comparison-law reconstruction uses this to align the original selected witness with the
restricted witness's boundary transport. -/
private theorem transport_program_heq {A B : Signature.{u}} (a : Arity A.SortType)
    {f g : A.SortType → B.SortType} (h : f = g)
    (e : TensorExpression k B (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    HEq (h ▸ e) e := by
  cases h; rfl

/-- Reembedding the restricted comparison equation for a retained total recovers the
original selected comparison equation. Support of the representatives supplies the
primitive lifts, and sort equality accounts for the dependent transport. -/
private theorem comparison_total_law_rename {i j : Interpretation P Q}
    (w : ComparisonWitness i j) (U : Context P) (V : Context Q)
    (hi : Supported i U V) (hj : Supported j U V) (f : U.selected.signature.Total) :
    (equation ((restricted_comparison_sorts w U V hi hj) ▸
        (restrictedInterpretation i U V hi).total f)
      ((restrictedInterpretation j U V hj).total f)).rename V.names.val =
    equation (w.sorts ▸ i.total (U.names.val.onTotal f))
      (j.total (U.names.val.onTotal f)) := by
  have hI := (restrictedPrograms_spec i U V hi).2.1 f
  have hJ := (restrictedPrograms_spec j U V hj).2.1 f
  have hShapes := program_shapes j.toSubstitution U.names.val V
    (restrictedPrograms j U V hj).onSort (restrictedPrograms_spec j U V hj).1 _ _
    (U.names.val.totalArity f)
  have hSmall := rename_transport_program V.names.val (U.selected.signature.totalArity f)
    (restricted_comparison_sorts w U V hi hj) ((restrictedInterpretation i U V hi).total f)
  have hLarge := transport_program_heq (P.signature.totalArity (U.names.val.onTotal f))
    w.sorts (i.total (U.names.val.onTotal f))
  exact tensorLaw_ext_heq hShapes.1 hShapes.2 (hSmall.trans (hI.trans hLarge.symm)) hJ

/-- Reembedding the restricted comparison equation for a retained quantity recovers the
original selected equation. This identifies the conclusion of its restricted witness
tree while retaining the ordered primitive arity. -/
private theorem comparison_quantity_law_rename {i j : Interpretation P Q}
    (w : ComparisonWitness i j) (U : Context P) (V : Context Q)
    (hi : Supported i U V) (hj : Supported j U V) (q : U.selected.signature.Quantity) :
    (equation ((restricted_comparison_sorts w U V hi hj) ▸
        (restrictedInterpretation i U V hi).quantity q)
      ((restrictedInterpretation j U V hj).quantity q)).rename V.names.val =
    equation (w.sorts ▸ i.quantity (U.names.val.onQuantity q))
      (j.quantity (U.names.val.onQuantity q)) := by
  have hI := (restrictedPrograms_spec i U V hi).2.2 q
  have hJ := (restrictedPrograms_spec j U V hj).2.2 q
  have hShapes := program_shapes j.toSubstitution U.names.val V
    (restrictedPrograms j U V hj).onSort (restrictedPrograms_spec j U V hj).1 _ _
    (U.names.val.quantityArity q)
  have hSmall := rename_transport_program V.names.val (U.selected.signature.quantityArity q)
    (restricted_comparison_sorts w U V hi hj) ((restrictedInterpretation i U V hi).quantity q)
  have hLarge := transport_program_heq (P.signature.quantityArity (U.names.val.onQuantity q))
    w.sorts (i.quantity (U.names.val.onQuantity q))
  exact tensorLaw_ext_heq hShapes.1 hShapes.2 (hSmall.trans (hI.trans hLarge.symm)) hJ

/-- Restrict a selected equivalence, keeping its precise trees also when used for
identity and composition comparisons between representatives. -/
def restrictComparison {i j : Interpretation P Q} (w : ComparisonWitness i j)
    (U : Context P) (V : Context Q) (hi : Supported i U V) (hj : Supported j U V)
    (hw : ComparisonSupported w U V) :
    ComparisonWitness (restrictedInterpretation i U V hi) (restrictedInterpretation j U V hj) where
  sorts := restricted_comparison_sorts w U V hi hj
  total f := ⟨(w.total (U.names.val.onTotal f)).val.restrict V (hw.total f), by
    have checked := (w.total (U.names.val.onTotal f)).property
    have he : lawSupport Q (equation (w.sorts ▸ i.total (U.names.val.onTotal f))
        (j.total (U.names.val.onTotal f))) ⊆ V.kept :=
      fun _ hx => hw.total f (checked.lawSupport_subset hx)
    have hr := checked.restrict V (hw.total f) he
    have hEq := law_rename_injective V.names
      ((V.liftEquation_rename _ he).trans (comparison_total_law_rename w U V hi hj f).symm)
    rw [hEq] at hr
    exact hr⟩
  quantity q := ⟨(w.quantity (U.names.val.onQuantity q)).val.restrict V (hw.quantity q), by
    have checked := (w.quantity (U.names.val.onQuantity q)).property
    have he : lawSupport Q (equation (w.sorts ▸ i.quantity (U.names.val.onQuantity q))
        (j.quantity (U.names.val.onQuantity q))) ⊆ V.kept :=
      fun _ hx => hw.quantity q (checked.lawSupport_subset hx)
    have hr := checked.restrict V (hw.quantity q) he
    have hEq := law_rename_injective V.names
      ((V.liftEquation_rename _ he).trans (comparison_quantity_law_rename w U V hi hj q).symm)
    rw [hEq] at hr
    exact hr⟩

omit [CommRing k] in
/-- Equal substitutions have heterogeneously equal total replacement programs despite
dependent arity types. This projects a substitution square to the program equality
needed for comparison transport. -/
private theorem subst_total_heq {A B : Signature.{u}} {i j : Substitution k A B}
    (h : i = j) (f : A.Total) : HEq (i.total f) (j.total f) := by cases h; rfl

omit [CommRing k] in
/-- Project substitution equality to heterogeneous equality of a quantity replacement. The
helper extracts primitive data from context squares without requiring definitionally
identical sort maps. -/
private theorem subst_quantity_heq {A B : Signature.{u}} {i j : Substitution k A B}
    (h : i = j) (q : A.Quantity) : HEq (i.quantity q) (j.quantity q) := by cases h; rfl

/-- Read sort and primitive-program reembedding equalities from an actual substitution
square. This supports comparison restriction for arbitrary smaller interpretations,
including identity and composite representatives. -/
private theorem programSquare_spec (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (i' : Interpretation U.selected V.selected)
    (square : i.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp i'.toSubstitution) :
    (∀ s, V.names.val.onSort (i'.onSort s) = i.onSort (U.names.val.onSort s)) ∧
    (∀ f, HEq ((i'.total f).rename V.names.val) (i.total (U.names.val.onTotal f))) ∧
    (∀ q, HEq ((i'.quantity q).rename V.names.val) (i.quantity (U.names.val.onQuantity q))) := by
  refine ⟨(fun s => (congrFun (congrArg Substitution.onSort square) s).symm), ?_, ?_⟩
  · intro f
    have hRight := (substitution_comp_total_heq i'.toSubstitution (.ofNames V.names.val) f).trans
      (heq_of_eq (Substitution.ofNames_expression V.names.val (i'.total f)))
    exact hRight.symm.trans ((subst_total_heq square f).symm.trans
      (comp_names_inner_total i.toSubstitution U.names.val f))
  · intro q
    have hRight := (substitution_comp_quantity_heq i'.toSubstitution (.ofNames V.names.val) q).trans
      (heq_of_eq (Substitution.ofNames_expression V.names.val (i'.quantity q)))
    exact hRight.symm.trans ((subst_quantity_heq square q).symm.trans
      (comp_names_inner_quantity i.toSubstitution U.names.val q))

/-- Reflect a selected comparison's sort equality into any pair of smaller representatives
satisfying context squares. Injectivity of the target inclusion supplies the common
smaller sort map needed to type their comparison equations. -/
private theorem comparisonSquare_sorts {i j : Interpretation P Q} (w : ComparisonWitness i j)
    (U : Context P) (V : Context Q) (i' j' : Interpretation U.selected V.selected)
    (si : i.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp i'.toSubstitution)
    (sj : j.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp j'.toSubstitution) : i'.onSort = j'.onSort := by
  funext s
  apply V.names.property.1
  exact ((programSquare_spec i U V i' si).1 s).trans
    ((congrFun w.sorts (U.names.val.onSort s)).trans ((programSquare_spec j U V j' sj).1 s).symm)

/-- Identify the reembedded total-comparison equation from arbitrary context squares with
the original selected equation. This allows the original total witness tree to be
restricted for identity and composition comparisons. -/
private theorem comparisonSquare_total_law {i j : Interpretation P Q} (w : ComparisonWitness i j)
    (U : Context P) (V : Context Q) (i' j' : Interpretation U.selected V.selected)
    (si : i.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp i'.toSubstitution)
    (sj : j.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp j'.toSubstitution) (f : U.selected.signature.Total) :
    (equation (comparisonSquare_sorts w U V i' j' si sj ▸ i'.total f) (j'.total f)).rename V.names.val =
      equation (w.sorts ▸ i.total (U.names.val.onTotal f)) (j.total (U.names.val.onTotal f)) := by
  have hI := (programSquare_spec i U V i' si).2.1 f
  have hJ := (programSquare_spec j U V j' sj).2.1 f
  have hShapes := program_shapes j.toSubstitution U.names.val V j'.onSort
    (programSquare_spec j U V j' sj).1 _ _ (U.names.val.totalArity f)
  have hSmall := rename_transport_program V.names.val (U.selected.signature.totalArity f)
    (comparisonSquare_sorts w U V i' j' si sj) (i'.total f)
  have hLarge := transport_program_heq (P.signature.totalArity (U.names.val.onTotal f))
    w.sorts (i.total (U.names.val.onTotal f))
  exact tensorLaw_ext_heq hShapes.1 hShapes.2 (hSmall.trans (hI.trans hLarge.symm)) hJ

/-- Identify the reembedded quantity-comparison equation from arbitrary context squares with
the original selected equation. The square specifications retain primitive syntax and
ordered boundaries needed by the restricted quantity witness. -/
private theorem comparisonSquare_quantity_law {i j : Interpretation P Q} (w : ComparisonWitness i j)
    (U : Context P) (V : Context Q) (i' j' : Interpretation U.selected V.selected)
    (si : i.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp i'.toSubstitution)
    (sj : j.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp j'.toSubstitution) (q : U.selected.signature.Quantity) :
    (equation (comparisonSquare_sorts w U V i' j' si sj ▸ i'.quantity q) (j'.quantity q)).rename V.names.val =
      equation (w.sorts ▸ i.quantity (U.names.val.onQuantity q)) (j.quantity (U.names.val.onQuantity q)) := by
  have hI := (programSquare_spec i U V i' si).2.2 q
  have hJ := (programSquare_spec j U V j' sj).2.2 q
  have hShapes := program_shapes j.toSubstitution U.names.val V j'.onSort
    (programSquare_spec j U V j' sj).1 _ _ (U.names.val.quantityArity q)
  have hSmall := rename_transport_program V.names.val (U.selected.signature.quantityArity q)
    (comparisonSquare_sorts w U V i' j' si sj) (i'.quantity q)
  have hLarge := transport_program_heq (P.signature.quantityArity (U.names.val.onQuantity q))
    w.sorts (i.quantity (U.names.val.onQuantity q))
  exact tensorLaw_ext_heq hShapes.1 hShapes.2 (hSmall.trans (hI.trans hLarge.symm)) hJ

/-- Construct a smaller comparison using the original selected total and quantity trees and
the supplied context squares. Comparison support justifies nodewise restriction; the
squares identify its conclusions even when the smaller representatives are identities or
composites. -/
private def comparisonBySquares {i j : Interpretation P Q} (w : ComparisonWitness i j)
    (U : Context P) (V : Context Q) (i' j' : Interpretation U.selected V.selected)
    (si : i.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp i'.toSubstitution)
    (sj : j.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp j'.toSubstitution)
    (hw : ComparisonSupported w U V) : ComparisonWitness i' j' where
  sorts := comparisonSquare_sorts w U V i' j' si sj
  total f := ⟨(w.total (U.names.val.onTotal f)).val.restrict V (hw.total f), by
    have checked := (w.total (U.names.val.onTotal f)).property
    have he : lawSupport Q (equation (w.sorts ▸ i.total (U.names.val.onTotal f))
        (j.total (U.names.val.onTotal f))) ⊆ V.kept :=
      fun _ hx => hw.total f (checked.lawSupport_subset hx)
    have hr := checked.restrict V (hw.total f) he
    have hEq := law_rename_injective V.names ((V.liftEquation_rename _ he).trans
      (comparisonSquare_total_law w U V i' j' si sj f).symm)
    rw [hEq] at hr
    exact hr⟩
  quantity q := ⟨(w.quantity (U.names.val.onQuantity q)).val.restrict V (hw.quantity q), by
    have checked := (w.quantity (U.names.val.onQuantity q)).property
    have he : lawSupport Q (equation (w.sorts ▸ i.quantity (U.names.val.onQuantity q))
        (j.quantity (U.names.val.onQuantity q))) ⊆ V.kept :=
      fun _ hx => hw.quantity q (checked.lawSupport_subset hx)
    have hr := checked.restrict V (hw.quantity q) he
    have hEq := law_rename_injective V.names ((V.liftEquation_rename _ he).trans
      (comparisonSquare_quantity_law w U V i' j' si sj q).symm)
    rw [hEq] at hr
    exact hr⟩

omit [CommRing k] in
/-- Remove the outer identity-names substitution from a composite by pointwise program
equality. This syntactic unit law supplies the identity context square used to restrict
chosen unit comparisons. -/
private theorem subst_comp_unit_left {A B : Signature.{u}} (i : Substitution k A B) :
    (Substitution.ofNames (SignatureNames.identity B)).comp i = i := by
  apply subst_ext_pointwise (i := (Substitution.ofNames (SignatureNames.identity B)).comp i) (j := i) rfl
  · intro f
    exact (substitution_comp_total_heq i (.ofNames (SignatureNames.identity B)) f).trans
      (substitution_expression_identity (i.total f))
  · intro q
    exact (substitution_comp_quantity_heq i (.ofNames (SignatureNames.identity B)) q).trans
      (substitution_expression_identity (i.quantity q))

omit [CommRing k] in
/-- Remove the inner identity-names substitution while retaining the written primitive
replacements. Together with the other unit law, this establishes the square for the
actual identity representative. -/
private theorem subst_comp_unit_right {A B : Signature.{u}} (i : Substitution k A B) :
    i.comp (.ofNames (SignatureNames.identity A)) = i := by
  apply subst_ext_pointwise (i := i.comp (.ofNames (SignatureNames.identity A))) (j := i) rfl
  · intro f
    exact comp_names_inner_total i (SignatureNames.identity A) f
  · intro q
    exact comp_names_inner_quantity i (SignatureNames.identity A) q

omit [CommRing k] in
/-- Auxiliary API for the selected declaration contexts of Section 7.1: associativity
of written substitution composes the context squares for fixed interpretations. -/
theorem subst_comp_assoc {A B C E : Signature.{u}} (i : Substitution k A B)
    (j : Substitution k B C) (m : Substitution k C E) :
    (m.comp j).comp i = m.comp (j.comp i) := by
  apply subst_ext_pointwise (i := (m.comp j).comp i) (j := m.comp (j.comp i)) rfl
  · intro f
    have hm := substitution_expression_heq m
      (congrArg TensorShape.arguments (List.map_map (f := i.onSort) (g := j.onSort) (l := (A.totalArity f).inputs)).symm) rfl
      (substitution_comp_total_heq i j f)
    exact (substitution_comp_total_heq i (m.comp j) f).trans
      ((substitution_expression_comp j m (i.total f)).symm.trans
        (hm.symm.trans (substitution_comp_total_heq (j.comp i) m f).symm))
  · intro q
    have hm := substitution_expression_heq m
      (congrArg TensorShape.arguments (List.map_map (f := i.onSort) (g := j.onSort) (l := (A.quantityArity q).inputs)).symm) rfl
      (substitution_comp_quantity_heq i j q)
    exact (substitution_comp_quantity_heq i (m.comp j) q).trans
      ((substitution_expression_comp j m (i.quantity q)).symm.trans
        (hm.symm.trans (substitution_comp_quantity_heq (j.comp i) m q).symm))

/-- The original and selected identity interpretations form a substitution square with the
context inclusion. This provides concrete endpoints for transporting a frozen unit-
comparison tree. -/
private theorem identity_context_square (U : Context P) :
    (Interpretation.identity P).toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames U.names.val).comp (Interpretation.identity U.selected).toSubstitution := by
  exact (subst_comp_unit_left _).trans (subst_comp_unit_right _).symm

/-- Compose two given substitution squares to obtain the square for the actual composite
representatives. This supplies the endpoints needed to restrict a chosen composition-
comparison tree without changing that tree. -/
private theorem composite_context_square (i : Interpretation P Q) (j : Interpretation Q W)
    (U : Context P) (V : Context Q) (Z : Context W)
    (i' : Interpretation U.selected V.selected) (j' : Interpretation V.selected Z.selected)
    (si : i.toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames V.names.val).comp i'.toSubstitution)
    (sj : j.toSubstitution.comp (.ofNames V.names.val) =
      (Substitution.ofNames Z.names.val).comp j'.toSubstitution) :
    (j.comp i).toSubstitution.comp (.ofNames U.names.val) =
      (Substitution.ofNames Z.names.val).comp (j'.comp i').toSubstitution := by
  change (j.toSubstitution.comp i.toSubstitution).comp (.ofNames U.names.val) =
    (Substitution.ofNames Z.names.val).comp (j'.toSubstitution.comp i'.toSubstitution)
  rw [subst_comp_assoc, si, ← subst_comp_assoc, sj, subst_comp_assoc]

/-- Fixed representatives and the particular comparison trees chosen for their units
and composites in a small theory index. -/
structure ChosenInterpretations (k : Type u) [CommRing k] (J : Type j) [Category.{h} J] where
  presentation : J → Presentation k
  rep : ∀ {i j : J}, (i ⟶ j) → Interpretation (presentation i) (presentation j)
  unit : ∀ i, ComparisonWitness (rep (𝟙 i)) (Interpretation.identity (presentation i))
  composition : ∀ {i j m : J} (f : i ⟶ j) (g : j ⟶ m),
    ComparisonWitness (rep (f ≫ g)) ((rep g).comp (rep f))

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations k J)

/-- The choices give the actual functor into the category quotienting by derivability. -/
def ChosenInterpretations.theoryFunctor : J ⥤ Presentation k where
  obj := D.presentation
  map f := (D.rep f).arrow
  map_id i := Quotient.sound ⟨D.unit i⟩
  map_comp f g := Quotient.sound ⟨D.composition f g⟩

/-- Supports include the specifically chosen representative, unit and composition trees. -/
structure ChosenInterpretations.Closed (U : ∀ i, Context (D.presentation i)) : Prop where
  representative : ∀ {i j} (f : i ⟶ j), Supported (D.rep f) (U i) (U j)
  unit : ∀ i, ComparisonSupported (D.unit i) (U i) (U i)
  composition : ∀ {i j m} (f : i ⟶ j) (g : j ⟶ m),
    ComparisonSupported (D.composition f g) (U i) (U m)

/-- The declared selected presentations with the specified retained representatives
and comparison witnesses. Each witness is the restriction of the given tree. -/
def ChosenInterpretations.restrict (U : ∀ i, Context (D.presentation i)) (h : D.Closed U) :
    ChosenInterpretations k J := by
  let rep : ∀ {i j : J}, (i ⟶ j) → Interpretation (U i).selected (U j).selected :=
    fun {_ _} f => restrictedInterpretation (D.rep f) _ _ (h.representative f)
  let unit (i : J) : ComparisonWitness (rep (𝟙 i)) (Interpretation.identity (U i).selected) :=
    comparisonBySquares (D.unit i) (U i) (U i) (rep (𝟙 i)) (Interpretation.identity (U i).selected)
      (restrictedPrograms_square (D.rep (𝟙 i)) _ _ (h.representative (𝟙 i)))
      (identity_context_square (U i)) (h.unit i)
  let composition {i j m : J} (f : i ⟶ j) (g : j ⟶ m) :
      ComparisonWitness (rep (f ≫ g)) ((rep g).comp (rep f)) :=
    comparisonBySquares (D.composition f g) (U i) (U m) (rep (f ≫ g)) ((rep g).comp (rep f))
      (restrictedPrograms_square (D.rep (f ≫ g)) _ _ (h.representative (f ≫ g)))
      (composite_context_square (D.rep f) (D.rep g) (U i) (U j) (U m) (rep f) (rep g)
        (restrictedPrograms_square (D.rep f) _ _ (h.representative f))
        (restrictedPrograms_square (D.rep g) _ _ (h.representative g))) (h.composition f g)
  exact ⟨fun i => (U i).selected, rep, unit, composition⟩

/-- A closed family restricts each arrow index and all the particular comparison trees.
The identities and composites of the resulting theory functor are witnessed by exactly
the original trees on each retained declaration. -/
theorem ChosenInterpretations.restricted_exists (U : ∀ i, Context (D.presentation i))
    (h : D.Closed U) :
    ∃ E : ChosenInterpretations k J,
      (∀ i, E.presentation i = (U i).selected) ∧
      (∀ {i j} (f : i ⟶ j), HEq (E.rep f)
        (restrictedInterpretation (D.rep f) (U i) (U j) (h.representative f))) ∧
      (∀ i, ∀ a b, HEq a b →
        HEq ((E.unit i).total a).val (((D.unit i).total ((U i).names.val.onTotal b)).val.restrict
          (U i) ((h.unit i).total b))) ∧
      (∀ i, ∀ a b, HEq a b →
        HEq ((E.unit i).quantity a).val (((D.unit i).quantity ((U i).names.val.onQuantity b)).val.restrict
          (U i) ((h.unit i).quantity b))) ∧
      (∀ {i j m} (f : i ⟶ j) (g : j ⟶ m), ∀ a b, HEq a b →
        HEq ((E.composition f g).total a).val
          (((D.composition f g).total ((U i).names.val.onTotal b)).val.restrict
            (U m) ((h.composition f g).total b))) ∧
      (∀ {i j m} (f : i ⟶ j) (g : j ⟶ m), ∀ a b, HEq a b →
        HEq ((E.composition f g).quantity a).val
          (((D.composition f g).quantity ((U i).names.val.onQuantity b)).val.restrict
            (U m) ((h.composition f g).quantity b))) := by
  let rep : ∀ {i j : J}, (i ⟶ j) → Interpretation (U i).selected (U j).selected :=
    fun {_ _} f => restrictedInterpretation (D.rep f) _ _ (h.representative f)
  let unit (i : J) : ComparisonWitness (rep (𝟙 i)) (Interpretation.identity (U i).selected) :=
    comparisonBySquares (D.unit i) (U i) (U i) (rep (𝟙 i)) (Interpretation.identity (U i).selected)
      (restrictedPrograms_square (D.rep (𝟙 i)) _ _ (h.representative (𝟙 i)))
      (identity_context_square (U i)) (h.unit i)
  let composition {i j m : J} (f : i ⟶ j) (g : j ⟶ m) :
      ComparisonWitness (rep (f ≫ g)) ((rep g).comp (rep f)) :=
    comparisonBySquares (D.composition f g) (U i) (U m) (rep (f ≫ g)) ((rep g).comp (rep f))
      (restrictedPrograms_square (D.rep (f ≫ g)) _ _ (h.representative (f ≫ g)))
      (composite_context_square (D.rep f) (D.rep g) (U i) (U j) (U m) (rep f) (rep g)
        (restrictedPrograms_square (D.rep f) _ _ (h.representative f))
        (restrictedPrograms_square (D.rep g) _ _ (h.representative g))) (h.composition f g)
  let E : ChosenInterpretations k J := ⟨fun i => (U i).selected, rep, unit, composition⟩
  refine ⟨E, (fun _ => rfl), (fun {_ _} _ => HEq.rfl), ?_, ?_, ?_, ?_⟩
  · intro i a b hab
    cases eq_of_heq hab
    rfl
  · intro i a b hab
    cases eq_of_heq hab
    rfl
  · intro i j m f g a b hab
    cases eq_of_heq hab
    rfl
  · intro i j m f g a b hab
    cases eq_of_heq hab
    rfl

end SHIGURE.SemanticChanges.TensorTheory
