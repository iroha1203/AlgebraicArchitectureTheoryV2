import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityRawExpressions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexScalarLawCompiler

/-! # Vertex support of written native scalar Laws

## Implementation notes

Definition 8.5 uses the operation and quantity declarations at the vertex
where a Law is written. This module checks the Chapter 6 syntax directly.
In particular, a zero linear map still has its written source and target,
and a sum includes the types of all its summands. The native signature in
this presentation has module carriers and an empty family of set sorts.

The normalizer can discard entire expressions. Induction on the raw syntax
proves that every term in its finite expansion still uses the declared
primitives. This yields the support required by the Part I scalar compiler.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.ScalarLawCompiler

open SHIGURE.StackQuantities DeclaredQuantity

variable {V : VertexSignatures} {k : Type u}
variable {m : ℕ} (original : Fin m → Fin V.primitiveCount) (v : Fin V.vertexCount)

private abbrev NativeSignature := scalarLawSignature (V := V) original

private def typeSupports : LinearInputType (Sorts.{u} (NativeSignature (V := V) original)) Sets → Prop
  | .scalar => True
  | .module s => (V.sortOwner s.down).At v
  | .freeSet j => PEmpty.elim j
  | .sum _ ps => ∀ i, typeSupports (ps i)
  | .tensor p q => typeSupports p ∧ typeSupports q

variable {kind : Fin m → Bool} {n : ℕ} {ctx : Fin n → Fin V.carrierCount}

private abbrev NativeLinear :=
  LinearExpression (k := k) (Sorts.{u} (NativeSignature (V := V) original)) Sets
    (DeclaredQuantity.signature (NativeSignature (V := V) original) kind)

private def linearSupports : ∀ {p q}, NativeLinear (k := k) (kind := kind) original p q → Prop
  | _, _, .primitive op => (V.primitiveOwner (original op.down.val)).At v
  | _, _, .identity p => typeSupports original v p
  | _, _, .zero p q => typeSupports original v p ∧ typeSupports original v q
  | _, _, .compose f g => linearSupports f ∧ linearSupports g
  | _, _, .add f g => linearSupports f ∧ linearSupports g
  | _, _, .scale _ f => linearSupports f
  | _, _, .tensor f g => linearSupports f ∧ linearSupports g
  | _, _, .include _ ps _ => ∀ i, typeSupports original v (ps i)
  | _, _, .sumMap _ ps q f =>
    (∀ i, typeSupports original v (ps i)) ∧ typeSupports original v q ∧ ∀ i, linearSupports (f i)
  | _, _, .swap p q => typeSupports original v p ∧ typeSupports original v q
  | _, _, .associate p q r =>
    typeSupports original v p ∧ typeSupports original v q ∧ typeSupports original v r
  | _, _, .associateInv p q r =>
    typeSupports original v p ∧ typeSupports original v q ∧ typeSupports original v r

private abbrev NativeInput :=
  ModuleInputTerm (k := k) (σ := DeclaredQuantity.signature (NativeSignature (V := V) original) kind)
    setSignature (inputs ctx)

private def inputSupports : ∀ {p}, NativeInput (k := k) (kind := kind) (ctx := ctx) original p → Prop
  | _, .variable i => (V.sortOwner (ctx i)).At v
  | _, .scalar _ => True
  | .freeSet j, .setGenerator _ => PEmpty.elim j
  | _, .linear f t => linearSupports original v f ∧ inputSupports t
  | _, .tensor t w => inputSupports t ∧ inputSupports w
  | _, .add t w => inputSupports t ∧ inputSupports w

private abbrev NativeScalar :=
  ScalarLawTerm setSignature (inputs ctx) (quantities (NativeSignature (V := V) original) k kind)

private def scalarSupports : NativeScalar (k := k) (kind := kind) (ctx := ctx) original → Prop
  | .scalar _ => True
  | .quantity q t => (V.primitiveOwner (original q.down.val.1)).At v ∧ inputSupports original v t
  | .add a b => scalarSupports a ∧ scalarSupports b
  | .mul a b => scalarSupports a ∧ scalarSupports b
  | .neg a => scalarSupports a

variable [CommRing k]

/-- For Definition 8.5, both sides and the entire context of the written
Chapter 6 Law must use declarations at the original vertex. Primitive
incidence supplies the argument and result sorts of each named operation
or quantity. -/
def NativeOccursAt (l : NativeLaw (NativeSignature (V := V) original) k kind) : Prop :=
  (∀ i, (V.sortOwner (l.ctx i)).At v) ∧
    scalarSupports original v l.lhs ∧ scalarSupports original v l.rhs

omit [CommRing k] in
private theorem tuple_support [One k] : ∀ {d : ℕ} (a : Fin d → Fin V.carrierCount)
    (t : ∀ i, NativeInput (k := k) (kind := kind) (ctx := ctx) original
      (moduleSort (NativeSignature (V := V) original) (a i))),
    (∀ i, inputSupports original v (t i)) →
      inputSupports original v (tuple a t)
  | 0, _, _, _ => trivial
  | d + 1, a, t, h => ⟨h 0, tuple_support (fun j : Fin d => a j.succ) (fun j => t j.succ) (fun j => h j.succ)⟩

private theorem word_native_support (ops : ∀ f, (V.primitiveOwner (original f)).At v)
    (sorts : ∀ s, (V.sortOwner s).At v) :
    ∀ {s} (t : Word (NativeSignature (V := V) original) k kind ctx s),
    inputSupports original v t.native
  | _, .var i => sorts (ctx i)
  | _, .app p args => ⟨ops p.val, tuple_support original v _ _ (fun i => word_native_support ops sorts (args i))⟩
  | _, .zero s => ⟨⟨trivial, sorts s⟩, trivial⟩
  | _, .plus a b => ⟨word_native_support ops sorts a, word_native_support ops sorts b⟩
  | _, .scale _a t => ⟨sorts _, word_native_support ops sorts t⟩

private theorem source_native_support (ops : ∀ f, (V.primitiveOwner (original f)).At v)
    (sorts : ∀ s, (V.sortOwner s).At v)
    (t : Source (NativeSignature (V := V) original) k kind ctx) :
    scalarSupports original v t.native := by
  induction t with
  | scalar _ => exact trivial
  | quantity q args => exact ⟨ops q.val.1, tuple_support original v _ _ (fun i =>
      word_native_support original v ops sorts (args i))⟩
  | add _ _ ha hb => exact ⟨ha, hb⟩
  | mul _ _ ha hb => exact ⟨ha, hb⟩
  | neg _ ha => exact ha

/-- The tensor syntax of a coordinate Law has raw support when all carriers
and native primitives of its signature occur at the vertex. This supplies
the raw occurrence for Laws authored directly in the coordinate syntax. -/
theorem native_tuple_occursAt (l : DeclaredQuantity.Law (NativeSignature (V := V) original) k kind)
    (ops : ∀ f, (V.primitiveOwner (original f)).At v)
    (sorts : ∀ s, (V.sortOwner s).At v) :
    NativeOccursAt original v (⟨l.count, l.ctx, l.lhs.native, l.rhs.native⟩ :
      NativeLaw (NativeSignature (V := V) original) k kind) :=
  ⟨fun i => sorts (l.ctx i), source_native_support original v ops sorts l.lhs,
    source_native_support original v ops sorts l.rhs⟩

private def pureSupports : ∀ {p : LinearInputType (Sorts.{u} (NativeSignature (V := V) original)) Sets},
    Pure (NativeSignature (V := V) original) k kind ctx p → Prop
  | .scalar => fun _ => True
  | .module _ => fun t => typedSupports original v t.typed
  | .freeSet j => fun _ => PEmpty.elim j
  | .sum _ _ => fun t => pureSupports t.2
  | .tensor _ _ => fun t => pureSupports t.1 ∧ pureSupports t.2

private abbrev NativeExpansion (p : LinearInputType (Sorts.{u} (NativeSignature (V := V) original)) Sets) :=
  Expansion (k := k) (kind := kind) (Γ := ctx) p

private def expansionSupports {p} (xs : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original p) : Prop :=
  ∀ a ∈ xs, pureSupports original v a.2

private theorem singleton_support {p} (x : Pure (NativeSignature (V := V) original) k kind ctx p)
    (hx : pureSupports original v x) :
    expansionSupports original v (Expansion.singleton x) := by
  intro a ha
  rw [Expansion.singleton, List.mem_singleton] at ha
  subst a
  exact hx

omit [CommRing k] in
private theorem append_support {p} {xs ys : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original p}
    (hx : expansionSupports original v xs) (hy : expansionSupports original v ys) :
    expansionSupports original v (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hx a) (hy a)

private theorem scale_support {p} {xs : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original p}
    (a : k) (hx : expansionSupports original v xs) :
    expansionSupports original v (Expansion.scale a xs) := by
  intro b hb
  rw [Expansion.scale] at hb
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hb
  exact hx a' ha'

private theorem linear_support {p q}
    {xs : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original p}
    {f : Pure (NativeSignature (V := V) original) k kind ctx p →
      NativeExpansion (k := k) (kind := kind) (ctx := ctx) original q}
    (hx : expansionSupports original v xs)
    (hf : ∀ x, pureSupports original v x → expansionSupports original v (f x)) :
    expansionSupports original v (Expansion.linear xs f) := by
  intro b hb
  rw [Expansion.linear] at hb
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
  exact scale_support original v a.1 (hf a.2 (hx a ha)) b hb

private theorem tensor_support {p q}
    {xs : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original p}
    {ys : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original q}
    (hx : expansionSupports original v xs) (hy : expansionSupports original v ys) :
    expansionSupports original v (Expansion.tensor xs ys) := by
  intro b hb
  rw [Expansion.tensor] at hb
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  exact ⟨hx a ha, hy b' hb'⟩

omit [CommRing k] in
private theorem operands_support : ∀ {d : ℕ} (a : Fin d → Fin V.carrierCount)
    (x : Pure (NativeSignature (V := V) original) k kind ctx (domain (NativeSignature (V := V) original) a)),
    pureSupports original v x → ∀ i, typedSupports original v (operands a x i).typed
  | 0, _, _, _, i => i.elim0
  | d + 1, a, x, h, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [operands, Fin.cons_zero] using h.1
    · simpa only [operands, Fin.cons_succ] using
        operands_support (fun j : Fin d => a j.succ) x.2 h.2 j

private theorem applyLinear_support {p q} (f : NativeLinear (k := k) (kind := kind) original p q)
    (hf : linearSupports original v f) (x : Pure (NativeSignature (V := V) original) k kind ctx p)
    (hx : pureSupports original v x) :
    expansionSupports original v (applyLinear f x) := by
  induction f with
  | primitive op =>
    exact singleton_support original v _ ⟨hf, operands_support original v _ x hx⟩
  | identity _ => exact singleton_support original v x hx
  | zero _ _ => exact fun _ h => (List.not_mem_nil h).elim
  | compose f g ihf ihg => exact linear_support original v (ihf hf.1 x hx) (ihg hf.2)
  | add f g ihf ihg => exact append_support original v (ihf hf.1 x hx) (ihg hf.2 x hx)
  | scale a f ih => exact scale_support original v a (ih hf x hx)
  | tensor f g ihf ihg => exact tensor_support original v (ihf hf.1 x.1 hx.1) (ihg hf.2 x.2 hx.2)
  | «include» I ps i => exact singleton_support original v (p := .sum I ps) ⟨i, x⟩ hx
  | sumMap _ _ _ f ih => exact ih x.1 (hf.2.2 x.1) x.2 hx
  | swap p q => exact singleton_support original v (p := .tensor q p) (x.2, x.1) ⟨hx.2, hx.1⟩
  | associate p q r =>
    exact singleton_support original v (p := .tensor p (.tensor q r))
      (x.1.1, (x.1.2, x.2)) ⟨hx.1.1, hx.1.2, hx.2⟩
  | associateInv p q r =>
    exact singleton_support original v (p := .tensor (.tensor p q) r)
      ((x.1, x.2.1), x.2.2) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩

private theorem expandInput_support : ∀ {p} (t : NativeInput (k := k) (kind := kind) (ctx := ctx) original p),
    inputSupports original v t → expansionSupports original v (expandInput t)
  | _, .variable _, _ => singleton_support original v _ trivial
  | _, .scalar _, _ => fun _ _ => trivial
  | .freeSet j, .setGenerator _, _ => PEmpty.elim j
  | _, .linear f t, h => linear_support original v (expandInput_support t h.2)
      (applyLinear_support original v f h.1)
  | _, .tensor t w, h => tensor_support original v (expandInput_support t h.1) (expandInput_support w h.2)
  | _, .add t w, h => append_support original v (expandInput_support t h.1) (expandInput_support w h.2)

private theorem quantityExpansion_support
    (q : Component (NativeSignature (V := V) original) kind)
    (hq : (V.primitiveOwner (original q.val.1)).At v)
    (xs : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original
      (domain (NativeSignature (V := V) original) ((NativeSignature (V := V) original).input q.val.1)))
    (hxs : expansionSupports original v xs) :
    formulaSupports original v (quantityExpansion q xs).formula := by
  induction xs with
  | nil => exact trivial
  | cons a xs ih =>
    have head := hxs a List.mem_cons_self
    have tail := ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
    let sort : SortOccurrence original v
        ((NativeSignature (V := V) original).originalSort (V.output (original q.val.1))) :=
      ⟨⟨_, V.outputAt v _ hq⟩, rfl⟩
    exact ⟨⟨trivial, ⟨sort⟩, hq, operands_support original v _ a.2 head⟩, tail⟩

private theorem normalize_support (t : NativeScalar (k := k) (kind := kind) (ctx := ctx) original)
    (h : scalarSupports original v t) :
    formulaSupports original v (normalize t).formula := by
  induction t with
  | scalar _ => exact trivial
  | quantity q t => exact quantityExpansion_support original v q.down h.1 _ (expandInput_support original v t h.2)
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | neg a ih => exact ⟨trivial, ih h⟩

/-- Original native support implies support of its compiled Part I Law.
Every primitive in a surviving monomial comes from a supported raw
quantity application or a supported linear primitive. -/
theorem NativeOccursAt.compile {l : NativeLaw (NativeSignature (V := V) original) k kind}
    (h : NativeOccursAt original v l) :
    OccursAt original v l.declared.compile :=
  ⟨fun i => ⟨⟨⟨l.ctx i, h.1 i⟩, rfl⟩⟩,
    normalize_support original v l.lhs h.2.1, normalize_support original v l.rhs h.2.2⟩

private theorem writtenQuantity_support
    (q : Component (NativeSignature (V := V) original) kind)
    (hq : (V.primitiveOwner (original q.val.1)).At v)
    (xs : NativeExpansion (k := k) (kind := kind) (ctx := ctx) original
      (domain (NativeSignature (V := V) original) ((NativeSignature (V := V) original).input q.val.1)))
    (hxs : expansionSupports original v xs) :
    formulaSupports original v (writtenQuantity q xs).formula := by
  cases xs with
  | nil =>
    let s : SortOccurrence original v
        ((NativeSignature (V := V) original).originalSort (V.output (original q.val.1))) :=
      ⟨⟨_, V.outputAt v _ hq⟩, rfl⟩
    change formulaSupports original v (quantityAtZero (Γ := ctx) q).formula
    unfold quantityAtZero
    split
    · rename_i h
      exact ⟨trivial, ⟨s⟩, hq, fun i => (Fin.cast h i).elim0⟩
    · exact ⟨⟨s⟩, hq, fun _ => trivial⟩
  | cons a xs => exact quantityExpansion_support original v q hq (a :: xs) hxs

private theorem writtenScalar_support (t : NativeScalar (k := k) (kind := kind) (ctx := ctx) original)
    (h : scalarSupports original v t) :
    formulaSupports original v (writtenScalar t).formula := by
  induction t with
  | scalar _ => exact trivial
  | quantity q t =>
    exact writtenQuantity_support original v q.down h.1 _ (expandInput_support original v t h.2)
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | neg a ih => exact ⟨trivial, ih h⟩

/-- Every primitive in the finite written Law, including a quantity applied
to a zero input, is supported by the original local declarations. -/
theorem NativeOccursAt.writtenCompile {l : NativeLaw (NativeSignature (V := V) original) k kind}
    (h : NativeOccursAt original v l) :
    OccursAt original v l.written.compile :=
  ⟨fun i => ⟨⟨⟨l.ctx i, h.1 i⟩, rfl⟩⟩,
    writtenScalar_support original v l.lhs h.2.1, writtenScalar_support original v l.rhs h.2.2⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.ScalarLawCompiler
