import Formal.SHIGURE.Part2.Realizations.TensorRestriction
import Formal.SHIGURE.Part2.Realizations.PolynomialTerms

/-! # Syntactic renaming of polynomial Laws

Chapter 3 declaration restriction renames every variable position and
primitive of the polynomial syntax of Definition 6.1. Implementation
notes: recursion preserves zero, addition, and scalar literals as well as
all total and quantity applications. Arity equalities transport the
written terms; semantic compatibility is proved separately.
-/

namespace SHIGURE.RealizationFamilies

open CategoryTheory TensorRealization
open scoped TensorProduct

noncomputable section

universe u

variable {k R : Type u} [CommRing k] [CommRing R]
variable {small large : Signature.{u}}

/-- The ordered tuple comparison reads each original position after
renaming, an API fact used by polynomial primitive evaluation. -/
theorem reindexedTensorArguments_eq_reindex
    {S T : Type u} (f : S → T) (M : T → ModuleCat.{u} R)
    (Γ : List S) (s : S) (x : ∀ i : TensorPosition Γ, M (f i.1)) :
    reindexedTensorArguments f M (a := ⟨Γ, s⟩) rfl x =
      fun (i : TensorPosition (Γ.map f)) => Var.reindex f (C := fun t => (M t : Type u)) (fun j => x ⟨_, j⟩) i.2 := by
  unfold reindexedTensorArguments
  apply (Equiv.symm_apply_eq _).mpr
  funext i
  change (eqToIso (congrArg M (congrArg Sigma.fst
    (TensorPosition.mapEquiv_apply f Γ i)).symm)).hom.hom (x i) = _
  simp only [Equiv.symm_symm]
  have transport {a b : TensorPosition (Γ.map f)} (h : a = b)
      (y : ∀ j : TensorPosition (Γ.map f), M j.1) (z : M b.1)
      (hy : y b = z) :
      (eqToIso (congrArg M (congrArg Sigma.fst h).symm)).hom.hom z = y a := by
    subst b
    exact hy.symm
  exact transport (TensorPosition.mapEquiv_apply f Γ i)
    (fun j => Var.reindex f (C := fun t => (M t : Type u)) (fun j => x ⟨_, j⟩) j.2) (x i)
    (Var.reindex_mapSorts f (C := fun t => (M t : Type u)) (fun j => x ⟨_, j⟩) i.2)

/-- Reindexing a typed family commutes with applying a map at each sort.
This auxiliary API controls evaluation under polynomial syntax renaming. -/
theorem reindex_natural {S T : Type u} {C D : T → Type u} (f : S → T)
    (map : ∀ t, C t → D t) {Γ : List S}
    (values : ∀ {s}, Var Γ s → C (f s)) {t : T} (i : Var (Γ.map f) t) :
    map t (Var.reindex f values i) =
      Var.reindex f (C := D) (fun j => map _ (values j)) i := by
  induction Γ with
  | nil => exact nomatch i
  | cons s Γ ih =>
    cases i with
    | here => rfl
    | there j => exact ih (fun i => values (.there i)) j

namespace PolynomialTerm

/-- API for polynomial renaming: assemble a renamed primitive using its
actual ordered arity equation. Implementation notes: `Var.reindex` keeps
every argument position, including repeated sorts and empty arities. -/
def renameOperation (f : small.SortType → large.SortType)
    {Γ : List large.SortType} {a : Arity small.SortType} {b : Arity large.SortType}
    (shape : ⟨a.inputs.map f, f a.output⟩ = b)
    (make : (∀ i : TensorPosition b.inputs, PolynomialTerm k large Γ i.1) →
      PolynomialTerm k large Γ b.output)
    (args : ∀ i : TensorPosition a.inputs, PolynomialTerm k large Γ (f i.1)) :
    PolynomialTerm k large Γ (f a.output) := by
  subst b
  exact make (fun i => Var.reindex f (fun j => args ⟨_, j⟩) i.2)

/-- Rename the actual polynomial syntax along the Chapter 3 signature
map. Implementation notes: this recursive map retains every constructor
and each scalar literal rather than replacing terms by semantic values. -/
def rename (names : SignatureNames small large) {Γ : List small.SortType} :
    {s : small.SortType} → PolynomialTerm k small Γ s →
      PolynomialTerm k large (Γ.map names.onSort) (names.onSort s)
  | _, .var i => .var (i.mapSorts names.onSort)
  | _, .total f args => renameOperation names.onSort (names.totalArity f)
      (.total (names.onTotal f)) (fun i => rename names (args i))
  | _, .quantity q args => renameOperation names.onSort (names.quantityArity q)
      (.quantity (names.onQuantity q)) (fun i => rename names (args i))
  | _, .zero s => .zero (names.onSort s)
  | _, .add a b => .add (rename names a) (rename names b)
  | _, .smul a b => .smul a (rename names b)

/-- API for polynomial primitive renaming: evaluating the assembled
primitive is evaluating the original primitive on the reindexed values. -/
theorem eval_renameOperation (f : small.SortType → large.SortType)
    {Γ : List large.SortType} {a : Arity small.SortType} {b : Arity large.SortType}
    (shape : ⟨a.inputs.map f, f a.output⟩ = b)
    (make : (∀ i : TensorPosition b.inputs, PolynomialTerm k large Γ i.1) →
      PolynomialTerm k large Γ b.output)
    (c : k →+* R) (A : TensorStructure R large)
    (x : ∀ i : TensorPosition Γ, A.carrier i.1)
    (primitive : TensorOperation R A.carrier b)
    (compute : ∀ ys, (make ys).eval c A x = primitive (fun i => (ys i).eval c A x))
    (args : ∀ i : TensorPosition a.inputs, PolynomialTerm k large Γ (f i.1)) :
    (renameOperation f shape make args).eval c A x =
      cast (congrArg (fun a : Arity large.SortType => (A.carrier a.output : Type u)) shape.symm)
        (primitive (reindexedTensorArguments f A.carrier shape
          (fun i => (args i).eval c A x))) := by
  subst b
  rw [renameOperation, compute, reindexedTensorArguments_eq_reindex]
  congr 1
  funext i
  exact reindex_natural f (fun s (t : PolynomialTerm k large Γ s) => t.eval c A x)
    (fun j => args ⟨_, j⟩) i.2

/-- Every polynomial constructor evaluates compatibly with genuine
signature restriction. The inputs keep their original ordered positions. -/
theorem eval_rename (names : SignatureNames small large)
    {Γ : List small.SortType} {s : small.SortType} (t : PolynomialTerm k small Γ s)
    (c : k →+* R) (A : TensorStructure R large)
    (x : ∀ i : TensorPosition Γ, A.carrier (names.onSort i.1)) :
    (t.rename names).eval c A
        (reindexedTensorArguments names.onSort A.carrier (a := ⟨Γ, s⟩) rfl x) =
      t.eval c (A.restrict names) x := by
  induction t with
  | @var s i =>
    change reindexedTensorArguments names.onSort A.carrier (a := ⟨Γ, s⟩) rfl x
      ⟨names.onSort s, i.mapSorts names.onSort⟩ = _
    rw [reindexedTensorArguments_eq_reindex]
    exact Var.reindex_mapSorts _ _ i
  | total f args ih =>
    change (renameOperation names.onSort (names.totalArity f)
      (.total (names.onTotal f)) (fun i => (args i).rename names)).eval c A _ = _
    rw [eval_renameOperation _ _ _ c A _ (A.total (names.onTotal f)) (fun _ => rfl)]
    rw [eval, A.restrict_total_apply]
    exact congrArg (fun ys => cast
      (congrArg (fun a : Arity large.SortType => (A.carrier a.output : Type u))
        (names.totalArity f).symm)
      (A.total (names.onTotal f)
        (reindexedTensorArguments names.onSort A.carrier (names.totalArity f) ys)))
      (funext ih)
  | quantity q args ih =>
    change (renameOperation names.onSort (names.quantityArity q)
      (.quantity (names.onQuantity q)) (fun i => (args i).rename names)).eval c A _ = _
    rw [eval_renameOperation _ _ _ c A _ (A.quantity (names.onQuantity q)) (fun _ => rfl)]
    rw [eval, A.restrict_quantity_apply]
    exact congrArg (fun ys => cast
      (congrArg (fun a : Arity large.SortType => (A.carrier a.output : Type u))
        (names.quantityArity q).symm)
      (A.quantity (names.onQuantity q)
        (reindexedTensorArguments names.onSort A.carrier (names.quantityArity q) ys)))
      (funext ih)
  | zero s => rfl
  | add a b ha hb => rw [rename, eval, ha, hb, eval]
  | smul a b hb => rw [rename, eval, hb, eval]

end PolynomialTerm

section ScalarExtension

variable {S : Type u} [CommRing S] [Algebra R S]

/-- Reindexing an ordered tuple commutes with the unit map into each
scalar-extended carrier, for every actual arity equation. -/
theorem reindexedTensorArguments_unit {K L : Type u} (f : K → L)
    (M : L → ModuleCat.{u} R) {a : Arity K} {b : Arity L}
    (shape : ⟨a.inputs.map f, f a.output⟩ = b)
    (x : ∀ i : TensorPosition a.inputs, M (f i.1)) :
    reindexedTensorArguments f (extendCarriers R M S) shape
        (fun i => (1 : S) ⊗ₜ[R] x i) =
      fun i => (1 : S) ⊗ₜ[R] reindexedTensorArguments f M shape x i := by
  subst b
  rw [reindexedTensorArguments_eq_reindex, reindexedTensorArguments_eq_reindex]
  funext i
  exact (reindex_natural f (fun s (z : M s) => (1 : S) ⊗ₜ[R] z)
    (fun j => x ⟨_, j⟩) i.2).symm

/-- A renamed primitive on scalar-unit inputs is the unit tensor of the
original restricted primitive, with the same arity transport. -/
theorem restrictedOperation_extend_unit {K L : Type u} (f : K → L)
    (M : L → ModuleCat.{u} R) {a : Arity K} {b : Arity L}
    (shape : ⟨a.inputs.map f, f a.output⟩ = b) (primitive : TensorOperation R M b)
    (x : ∀ i : TensorPosition a.inputs, M (f i.1)) :
    cast (congrArg (fun a : Arity L => (extendCarriers R M S a.output : Type u)) shape.symm)
      (extendOperation R M S primitive
        (reindexedTensorArguments f (extendCarriers R M S) shape
          (fun i => (1 : S) ⊗ₜ[R] x i))) =
      (1 : S) ⊗ₜ[R] cast
        (congrArg (fun a : Arity L => (M a.output : Type u)) shape.symm)
        (primitive (reindexedTensorArguments f M shape x)) := by
  subst b
  rw [reindexedTensorArguments_unit, extendOperation_unit]
  rfl

/-- The canonical identity on scalar-extended carriers preserves every
restricted total primitive. It follows from multilinearity and scalar units. -/
theorem restrict_extend_total (names : SignatureNames small large)
    (A : TensorStructure R large) (f : small.Total) :
    (extendStructure R S (A.restrict names)).total f =
      ((extendStructure R S A).restrict names).total f := by
  apply multilinear_ext_unit R (A.restrict names).carrier S
  intro x
  change extendOperation R (A.restrict names).carrier S ((A.restrict names).total f)
    (fun i => (1 : S) ⊗ₜ[R] x i) = _
  rw [extendOperation_unit, A.restrict_total_apply names f]
  exact (restrictedOperation_extend_unit names.onSort A.carrier
    (names.totalArity f) (A.total (names.onTotal f)) x).symm.trans
      ((extendStructure R S A).restrict_total_apply names f _).symm

/-- The canonical identity on scalar-extended carriers preserves every
restricted quantity, including nullary quantities. -/
theorem restrict_extend_quantity (names : SignatureNames small large)
    (A : TensorStructure R large) (q : small.Quantity) :
    (extendStructure R S (A.restrict names)).quantity q =
      ((extendStructure R S A).restrict names).quantity q := by
  apply multilinear_ext_unit R (A.restrict names).carrier S
  intro x
  change extendOperation R (A.restrict names).carrier S ((A.restrict names).quantity q)
    (fun i => (1 : S) ⊗ₜ[R] x i) = _
  rw [extendOperation_unit, A.restrict_quantity_apply names q]
  exact (restrictedOperation_extend_unit names.onSort A.carrier
    (names.quantityArity q) (A.quantity (names.onQuantity q)) x).symm.trans
      ((extendStructure R S A).restrict_quantity_apply names q _).symm

/-- Restriction and coefficient extension have the identical carriers,
and the identity maps preserve every primitive. Implementation notes:
operation preservation is proved from their multilinearity, rather than
included as an input certificate. -/
@[simps onSort]
def restrictExtendHom (names : SignatureNames small large) (A : TensorStructure R large) :
    extendStructure R S (A.restrict names) ⟶ (extendStructure R S A).restrict names where
  onSort _ := LinearMap.id
  preservesTotal f x := congrArg (fun op => op x) (restrict_extend_total names A f)
  preservesQuantity q x := congrArg (fun op => op x) (restrict_extend_quantity names A q)

/-- Polynomial evaluation after extension agrees with the actual
restricted extended structure, by the identity preserving map above. -/
theorem PolynomialTerm.eval_restrict_extend (names : SignatureNames small large)
    {Γ : List small.SortType} {s : small.SortType} (t : PolynomialTerm k small Γ s)
    (c : k →+* S) (A : TensorStructure R large)
    (x : ∀ i : TensorPosition Γ, S ⊗[R] A.carrier (names.onSort i.1)) :
    t.eval c (extendStructure R S (A.restrict names)) x =
      t.eval c ((extendStructure R S A).restrict names) x :=
  t.eval_map c (restrictExtendHom names A) x

/-- Polynomial syntactic renaming commutes with every coefficient
extension, evaluated on all tuples of the actual extended carriers. -/
theorem PolynomialTerm.eval_rename_extend (names : SignatureNames small large)
    {Γ : List small.SortType} {s : small.SortType} (t : PolynomialTerm k small Γ s)
    (c : k →+* R) (A : TensorStructure R large)
    (x : ∀ i : TensorPosition Γ, S ⊗[R] A.carrier (names.onSort i.1)) :
    (t.rename names).eval ((algebraMap R S).comp c) (extendStructure R S A)
        (reindexedTensorArguments names.onSort (extendStructure R S A).carrier
          (a := ⟨Γ, s⟩) rfl x) =
      t.eval ((algebraMap R S).comp c) (extendStructure R S (A.restrict names)) x :=
  (t.eval_rename names ((algebraMap R S).comp c) (extendStructure R S A) x).trans
    (t.eval_restrict_extend names ((algebraMap R S).comp c) A x).symm

end ScalarExtension

/-- Ordered tuple renaming is surjective for an arbitrary sort map:
each occurrence keeps its position even when distinct sorts coincide. -/
theorem reindexedTensorArguments_surjective {K L : Type u} (f : K → L)
    (M : L → ModuleCat.{u} R) (Γ : List K) (s : K) :
    Function.Surjective (reindexedTensorArguments f M (a := ⟨Γ, s⟩) rfl) := by
  intro y
  let x (i : TensorPosition Γ) : M (f i.1) := y ⟨f i.1, i.2.mapSorts f⟩
  refine ⟨x, ?_⟩
  rw [reindexedTensorArguments_eq_reindex]
  have equal : (⟨fun {t} i => Var.reindex f (C := fun t => (M t : Type u))
      (fun j => x ⟨_, j⟩) i⟩ : Assignment (fun t => (M t : Type u)) (Γ.map f)) =
      ⟨fun i => y ⟨_, i⟩⟩ := by
    apply Assignment.ext_mapSorts f
    intro t i
    exact Var.reindex_mapSorts f (C := fun t => (M t : Type u)) (fun j => x ⟨_, j⟩) i
  exact funext fun i => congrArg (fun a : Assignment (fun t => (M t : Type u))
    (Γ.map f) => a i.2) equal

namespace PolynomialLaw

/-- Rename both written polynomial terms and their typed context.
Implementation notes: Law names and scalar literals remain unchanged;
the primitive signature map supplies the actual arity transport. -/
@[simps]
def rename (names : SignatureNames small large) {Γ : List small.SortType}
    {s : small.SortType} (law : PolynomialLaw k small Γ s) :
    PolynomialLaw k large (Γ.map names.onSort) (names.onSort s) where
  left := law.left.rename names
  right := law.right.rename names

/-- The renamed written polynomial Law holds universally exactly when
it holds in the restricted structure. Definition 6.1's quantification
over every coefficient algebra and every input tuple is retained. -/
theorem Holds_rename_iff (names : SignatureNames small large)
    {Γ : List small.SortType} {s : small.SortType} (law : PolynomialLaw k small Γ s)
    (c : k →+* R) (A : TensorStructure R large) :
    (law.rename names).Holds c A ↔ law.Holds c (A.restrict names) := by
  constructor
  · intro h S _ _ x
    have equal := h S (reindexedTensorArguments names.onSort (extendStructure R S A).carrier
      (a := ⟨Γ, s⟩) rfl x)
    exact (law.left.eval_rename_extend names c A x).symm.trans
      (equal.trans (law.right.eval_rename_extend names c A x))
  · intro h S _ _ y
    obtain ⟨x, rfl⟩ := reindexedTensorArguments_surjective names.onSort
      (extendStructure R S A).carrier Γ s y
    exact (law.left.eval_rename_extend names c A x).trans
      ((h S x).trans (law.right.eval_rename_extend names c A x).symm)

end PolynomialLaw

end

end SHIGURE.RealizationFamilies
