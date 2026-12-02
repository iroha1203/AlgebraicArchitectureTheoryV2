import Formal.SHIGURE.Part3.SemanticChanges.ComparisonSyntax
import Formal.SHIGURE.Part3.SemanticChanges.SetComparisonInterpretation

/-!
# Evaluation of the actual comparison Laws in sets

The set case of Theorem 7.6 connects the written shared-signature
presentation to independent fixed-data models and every structural map.
The primitive equations are actual `Law` expressions from ComparisonSyntax.

## Implementation notes

The two endpoint reducts and all new symbols determine the entire raw
comparison structure. No Law is assumed for the new symbols. Preservation
is proved equivalent to their written comparison Laws after amalgamation.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges

variable {P Q : Theory.{u}} (shared : SharedSignature P.signature Q.signature)
variable {closed : shared.IsSubsignature} (u : Interpretation P Q)
variable (compatible : shared.FixesSorts u.onSort) {data : Structure shared.signature}

/-- Independent source endpoint with the prescribed common fixed structure. -/
abbrev FixedSource := FixedModel P ⟨shared.left, closed.1⟩ data

/-- Independent target endpoint with exactly the same fixed structure. -/
abbrev FixedTarget := FixedModel Q ⟨shared.right, closed.2⟩ data

variable (A : FixedSource (closed := closed) (data := data) shared)
variable (B : FixedTarget (closed := closed) (data := data) shared)

include compatible in
/-- Fixed data and fixed-sort translation give the actual carrier equality. -/
theorem nativeFixedCarrierEq (s : P.signature.SortType)
    (hs : s ∈ Set.range shared.left.onSort) :
    A.model.obj.carrier s = B.model.obj.carrier (u.onSort s) := by
  obtain ⟨f, rfl⟩ := hs
  rw [compatible f]
  exact (A.carrier_eq f).trans (B.carrier_eq f).symm

/-- Arbitrary set maps assigned to precisely the newly declared `H_s`. -/
abbrev NativeSymbolValues := ∀ s : shared.VariableSort,
  A.model.obj.carrier s.val → B.model.obj.carrier (u.onSort s.val)

/-- Reconstruct all comparison-map components, using the shared identity at
the sorts without an added symbol. -/
noncomputable def nativeStateMap (H : NativeSymbolValues shared u A B) :
    SetComparisonValues u A.model B.model := by
  classical
  intro s x
  exact if hs : s ∈ Set.range shared.left.onSort then
    cast (nativeFixedCarrierEq shared u compatible A B s hs) x
  else H ⟨s, hs⟩ x

/-- On a shared sort the state map is the identity transported between the two fixed endpoint carriers. -/
theorem nativeStateMap_fixed (H : NativeSymbolValues shared u A B) (s : P.signature.SortType)
    (fixed : s ∈ Set.range shared.left.onSort) (x : A.model.obj.carrier s) :
    nativeStateMap shared u compatible A B H s x = cast (nativeFixedCarrierEq shared u compatible A B s fixed) x := by
  classical
  simp only [nativeStateMap, dif_pos fixed]

/-- On a variable sort the state map is the assigned unary comparison map at that source position. -/
theorem nativeStateMap_variable (H : NativeSymbolValues shared u A B) (s : P.signature.SortType)
    (variableSort : s ∉ Set.range shared.left.onSort) (x : A.model.obj.carrier s) :
    nativeStateMap shared u compatible A B H s x = H ⟨s, variableSort⟩ x := by
  classical
  simp only [nativeStateMap, dif_neg variableSort]

/-- A raw interpretation recovers the two independent endpoint structures
and assigns exactly the specified maps to every actual new symbol. -/
def RecoversNativeSymbols (H : NativeSymbolValues shared u A B)
    (M : Structure (shared.comparisonSignature u.onSort)) : Prop :=
  ∃ leftEq : (shared.sourceNames u.onSort).restrict M = A.model.obj,
  ∃ rightEq : (shared.targetNames u.onSort).restrict M = B.model.obj,
    ∀ (s : shared.VariableSort) (x : A.model.obj.carrier s.val),
      cast (congrArg (fun X => X.carrier (u.onSort s.val)) rightEq)
        (M.total (.inr s) (Assignment.cons
          (cast (congrArg (fun X => X.carrier s.val) leftEq).symm x) Assignment.empty)) = H s x

/-- An argument tuple expressed entirely in its carrier types. This removes
dependence on the signature chosen to name those types. -/
private def tupleType {S : Type u} (X : S → Type u) : List S → Type u
  | [] => PUnit
  | s :: rest => X s × tupleType X rest

/-- The positional tuple and the Part I assignment have the same values. -/
private def tupleEquiv {S : Type u} (X : S → Type u) : (Γ : List S) → Assignment X Γ ≃ tupleType X Γ
  | [] => ⟨fun _ => PUnit.unit, fun _ => Assignment.empty,
      fun xs => (Assignment.eq_empty xs).symm, fun x => by cases x; rfl⟩
  | _ :: Γ =>
      ⟨fun xs => (xs.head, tupleEquiv X Γ xs.tail),
       fun a => Assignment.cons a.1 ((tupleEquiv X Γ).symm a.2),
       fun xs => by
         change Assignment.cons xs.head ((tupleEquiv X Γ).symm ((tupleEquiv X Γ) xs.tail)) = xs
         rw [Equiv.symm_apply_apply, Assignment.cons_head_tail],
       fun a => by rcases a with ⟨x, xs⟩; exact congrArg (Prod.mk x) ((tupleEquiv X Γ).apply_symm_apply xs)⟩

/-- Renaming the sorts preserves the actual tuple type. -/
private theorem tupleType_map {S T : Type u} (f : S → T) (X : T → Type u) (Γ : List S) :
    tupleType (X ∘ f) Γ = tupleType X (Γ.map f) := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => exact congrArg (Prod (X (f s))) ih

/-- Transporting a pair along its tail-type equality preserves its head. -/
private theorem tuple_pair_heq {X Y Z : Type u} (e : Y = Z) (x : X) {y : Y} {z : Z} (h : HEq y z) :
    HEq (x, y) (x, z) := by
  cases e
  exact heq_of_eq (congrArg (Prod.mk x) (eq_of_heq h))

/-- Both descriptions of a renamed assignment yield the same carrier tuple. -/
private theorem tupleEquiv_map {S T : Type u} (f : S → T) (X : T → Type u) (Γ : List S)
    (a : Assignment (X ∘ f) Γ) :
    HEq (tupleEquiv (X ∘ f) Γ a) (tupleEquiv X (Γ.map f) (a.mapSorts f)) := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    rw [← Assignment.cons_head_tail a, Assignment.mapSorts_cons]
    exact tuple_pair_heq (tupleType_map f X Γ) a.head (ih a.tail)

/-- The inverse tuple equivalence recovers the renamed assignment from an
equal tuple of actual carrier values. -/
private theorem tupleEquiv_map_symm {S T : Type u} (f : S → T) (X : T → Type u) (Γ : List S)
    (a : tupleType (X ∘ f) Γ) (b : tupleType X (Γ.map f)) (same : HEq a b) :
    (((tupleEquiv (X ∘ f) Γ).symm a).mapSorts f) = (tupleEquiv X (Γ.map f)).symm b := by
  apply (tupleEquiv X (Γ.map f)).injective
  rw [Equiv.apply_symm_apply]
  have mapped := tupleEquiv_map f X Γ ((tupleEquiv (X ∘ f) Γ).symm a)
  rw [Equiv.apply_symm_apply] at mapped
  exact eq_of_heq (mapped.symm.trans same)

/-- Store a typed primitive value independently of the names used for its carrier types. -/
private abbrev PackedValue := Σ X : Type u, X

/-- Store a primitive function on its actual carrier tuple. -/
private def packFunction {S : Type u} {X : S → Type u} {Γ : List S} {Y : Type u}
    (f : Assignment X Γ → Y) : PackedValue :=
  ⟨tupleType X Γ → Y, fun a => f ((tupleEquiv X Γ).symm a)⟩

/-- Store a relation as the subset of carrier tuples on which it holds. -/
private def packRelation {S : Type u} {X : S → Type u} {Γ : List S}
    (r : Set (Assignment X Γ)) : PackedValue :=
  ⟨Set (tupleType X Γ), {a | (tupleEquiv X Γ).symm a ∈ r}⟩

/-- Retyping the inputs and output of a named primitive does not change its
stored function on carrier values. -/
private theorem packFunction_named {S T : Type u} (n : S → T) (X : T → Type u)
    {Γ : List S} {Δ : List T} (shape : Γ.map n = Δ) {Y Z : Type u} (out : Y = Z)
    (f : Assignment X Δ → Z) :
    packFunction (X := X ∘ n) (Γ := Γ) (fun a => cast out.symm (f (shape ▸ a.mapSorts n))) =
      packFunction f := by
  cases shape
  cases out
  refine Sigma.ext (congrArg (fun t => t → Y) (tupleType_map n X Γ)) ?_
  apply Function.hfunext (tupleType_map n X Γ)
  intro a b h
  exact heq_of_eq (congrArg f (tupleEquiv_map_symm n X Γ a b h))

/-- Retyping the inputs of a named relation preserves its subset of carrier tuples. -/
private theorem packRelation_named {S T : Type u} (n : S → T) (X : T → Type u)
    {Γ : List S} {Δ : List T} (shape : Γ.map n = Δ) (r : Set (Assignment X Δ)) :
    packRelation (X := X ∘ n) (Γ := Γ) {a | (shape ▸ a.mapSorts n : Assignment X Δ) ∈ r} =
      packRelation r := by
  cases shape
  refine Sigma.ext (congrArg Set (tupleType_map n X Γ)) ?_
  apply Function.hfunext (tupleType_map n X Γ)
  intro a b h
  exact heq_of_eq (congrArg (fun z => z ∈ r) (tupleEquiv_map_symm n X Γ a b h))

/-- Endpoints with common fixed data have the same stored values on shared
declarations. Packing a partial operation keeps its domain and value together. -/
@[ext] private structure PrimitiveValues (S : Signature.{u}) where
  /-- Actual carrier types. -/
  carrier : S.SortType → Type u
  /-- All primitive total functions. -/
  total : S.Total → PackedValue.{u}
  /-- All original relation subsets. -/
  relation : S.Rel → PackedValue.{u}
  /-- All partial functions together with their specified domains. -/
  partialOp : S.Partial → PackedValue.{u}
  /-- All quantity functions. -/
  quantity : S.Quantity → PackedValue.{u}

/-- Read the actual primitive values of a Part I structure. -/
private def primitiveValues {S : Signature.{u}} (M : Structure S) : PrimitiveValues S where
  carrier := M.carrier
  total f := packFunction (M.total f)
  relation r := packRelation (M.relation r)
  partialOp p := packFunction (M.applyOp (.partialOp p))
  quantity q := packFunction (M.quantity q)

/-- Restrict the table by taking the original value at each named primitive. -/
private def namedValues {S T : Signature.{u}} (n : SignatureNames S T) (M : PrimitiveValues T) :
    PrimitiveValues S :=
  ⟨M.carrier ∘ n.onSort, M.total ∘ n.onTotal, M.relation ∘ n.onRel,
    M.partialOp ∘ n.onPartial, M.quantity ∘ n.onQuantity⟩

/-- A partial graph transports its value type independently of the proof of definedness. -/
private theorem partCast {X Y : Type u} (h : X = Y) (x : Part Y) :
    (⟨x.Dom, fun hx => cast h.symm (x.get hx)⟩ : Part X) =
      cast (congrArg Part h).symm x := by
  cases h
  rfl

/-- A named reduct reads exactly the same carrier-tuple functions and
relations as the corresponding primitives of the original structure. -/
private theorem primitiveValues_restrict {S T : Signature.{u}} (n : SignatureNames S T) (M : Structure T) :
    primitiveValues (n.restrict M) = namedValues n (primitiveValues M) := by
  apply PrimitiveValues.ext
  · rfl
  · funext f
    exact packFunction_named n.onSort M.carrier (congrArg Arity.inputs (n.totalArity f))
      (congrArg (fun a => M.carrier a.output) (n.totalArity f)) (M.total (n.onTotal f))
  · funext r
    exact packRelation_named n.onSort M.carrier (n.relInputs r) (M.relation (n.onRel r))
  · funext p
    let hi := congrArg Arity.inputs (n.partialArity p)
    let ho := congrArg (fun a => M.carrier a.output) (n.partialArity p)
    let op := M.applyOp (.partialOp (n.onPartial p))
    have eq : (n.restrict M).applyOp (.partialOp p) =
        fun xs => cast (congrArg Part ho).symm (op (hi ▸ xs.mapSorts n.onSort)) := by
      funext xs
      exact partCast ho (op (hi ▸ xs.mapSorts n.onSort))
    change packFunction ((n.restrict M).applyOp (.partialOp p)) = packFunction op
    rw [eq]
    exact packFunction_named n.onSort M.carrier hi (congrArg Part ho) op
  · funext q
    exact packFunction_named n.onSort M.carrier (congrArg Arity.inputs (n.quantityArity q))
      (congrArg (fun a => M.carrier a.output) (n.quantityArity q)) (M.quantity (n.onQuantity q))

/-- A primitive table has the types prescribed by its own carriers and the
declared arities of its signature. -/
private structure CorrectTypes {S : Signature.{u}} (v : PrimitiveValues S) : Prop where
  /-- Type of a total function. -/
  total (f : S.Total) : (v.total f).1 = (tupleType v.carrier (S.totalArity f).inputs → v.carrier (S.totalArity f).output)
  /-- Type of a relation. -/
  relation (r : S.Rel) : (v.relation r).1 = Set (tupleType v.carrier (S.relInputs r))
  /-- Type of a partial function. -/
  partialOp (p : S.Partial) : (v.partialOp p).1 =
    (tupleType v.carrier (S.partialArity p).inputs → Part (v.carrier (S.partialArity p).output))
  /-- Type of a quantity. -/
  quantity (q : S.Quantity) : (v.quantity q).1 = (tupleType v.carrier (S.quantityArity q).inputs → v.carrier (S.quantityArity q).output)

/-- Reading a table produced by a structure gives its declared types. -/
private theorem correct_primitiveValues {S : Signature.{u}} (M : Structure S) : CorrectTypes (primitiveValues M) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Decode a stored value using the arity computed from the table's carriers. -/
private def readPacked (v : PackedValue.{u}) {X : Type u} (h : v.1 = X) : X := cast h v.2

/-- A table of actual well-typed values constructs a Part I structure; the
domain and value of a partial symbol are read from the very same partial function. -/
private def decodeValues {S : Signature.{u}} (v : PrimitiveValues S) (h : CorrectTypes v) : Structure S where
  carrier := v.carrier
  total f a := readPacked _ (h.total f) (tupleEquiv v.carrier _ a)
  relation r := {a | tupleEquiv v.carrier _ a ∈ readPacked _ (h.relation r)}
  partialDomain p := {a | (readPacked _ (h.partialOp p) (tupleEquiv v.carrier _ a)).Dom}
  partialValue p a := (readPacked _ (h.partialOp p) (tupleEquiv v.carrier _ a.val)).get a.property
  quantity q a := readPacked _ (h.quantity q) (tupleEquiv v.carrier _ a)

/-- Repacking a decoded function returns the same typed value. -/
private theorem packFunction_read {S : Type u} {X : S → Type u} {Γ : List S} {Y : Type u}
    (v : PackedValue.{u}) (h : v.1 = (tupleType X Γ → Y)) :
    packFunction (fun a : Assignment X Γ => readPacked _ h (tupleEquiv X Γ a)) = v := by
  obtain ⟨Z, f⟩ := v
  dsimp only at h
  subst Z
  apply congrArg (Sigma.mk (tupleType X Γ → Y))
  exact funext fun a => congrArg f ((tupleEquiv X Γ).apply_symm_apply a)

/-- Repacking a decoded subset returns its original typed table entry. -/
private theorem packRelation_read {S : Type u} {X : S → Type u} {Γ : List S}
    (v : PackedValue.{u}) (h : v.1 = Set (tupleType X Γ)) :
    packRelation {a : Assignment X Γ | tupleEquiv X Γ a ∈ readPacked _ h} = v := by
  obtain ⟨Z, r⟩ := v
  dsimp only at h
  subst Z
  apply congrArg (Sigma.mk (Set (tupleType X Γ)))
  apply Set.ext
  intro a
  change (tupleEquiv X Γ ((tupleEquiv X Γ).symm a) ∈ r) ↔ _
  rw [Equiv.apply_symm_apply]

/-- The carrier-tuple table of the decoded structure is the original table. -/
private theorem primitiveValues_decode {S : Signature.{u}} (v : PrimitiveValues S) (h : CorrectTypes v) :
    primitiveValues (decodeValues v h) = v := by
  apply PrimitiveValues.ext
  · rfl
  · funext f; exact packFunction_read _ (h.total f)
  · funext r; exact packRelation_read _ (h.relation r)
  · funext p; exact packFunction_read _ (h.partialOp p)
  · funext q; exact packFunction_read _ (h.quantity q)

/-- The typed table determines the structure, including the value function
on the possibly empty specified domain of every partial operation. -/
private theorem decode_primitiveValues {S : Signature.{u}} (M : Structure S) :
    decodeValues (primitiveValues M) (correct_primitiveValues M) = M := by
  apply Structure.ext (A := decodeValues (primitiveValues M) (correct_primitiveValues M)) (B := M) rfl
  · apply heq_of_eq
    funext f a
    exact congrArg (M.total f) ((tupleEquiv M.carrier _).symm_apply_apply a)
  · apply heq_of_eq
    funext r
    apply Set.ext
    intro a
    change ((tupleEquiv M.carrier _).symm (tupleEquiv M.carrier _ a) ∈ M.relation r) ↔ _
    rw [Equiv.symm_apply_apply]
  · apply heq_of_eq
    funext p
    apply Set.ext
    intro a
    change ((tupleEquiv M.carrier _).symm (tupleEquiv M.carrier _ a) ∈ M.partialDomain p) ↔ _
    rw [Equiv.symm_apply_apply]
  · apply Structure.partialValue_heq
    · funext p
      apply Set.ext
      intro a
      change ((tupleEquiv M.carrier _).symm (tupleEquiv M.carrier _ a) ∈ M.partialDomain p) ↔ _
      rw [Equiv.symm_apply_apply]
    · intro p a ha
      apply congrArg (M.partialValue p)
      exact Subtype.ext ((tupleEquiv M.carrier _).symm_apply_apply a.val)
  · apply heq_of_eq
    funext q a
    exact congrArg (M.quantity q) ((tupleEquiv M.carrier _).symm_apply_apply a)

/-- Equal well-typed tables decode to equal structures independently of the typing proofs. -/
private theorem decodeValues_congr {S : Signature.{u}} {v w : PrimitiveValues S} (e : v = w)
    (hv : CorrectTypes v) (hw : CorrectTypes w) : decodeValues v hv = decodeValues w hw := by
  cases e
  rfl

/-- Equality of all actual primitive table entries is equality of structures. -/
private theorem primitiveValues_injective {S : Signature.{u}} :
    Function.Injective (primitiveValues (S := S)) := by
  intro L R e
  calc
    L = decodeValues (primitiveValues L) (correct_primitiveValues L) := (decode_primitiveValues L).symm
    _ = decodeValues (primitiveValues R) (correct_primitiveValues R) := decodeValues_congr e _ _
    _ = R := decode_primitiveValues R

/-- A proposition on amalgamated names follows from its two endpoint cases. -/
private theorem onAmalgam {F L R : Type u} {l : F → L} {r : F → R}
    {p : DeclarationAmalgam l r → Prop}
    (hl : ∀ a, p (DeclarationAmalgam.left l r a)) (hr : ∀ b, p (DeclarationAmalgam.right l r b)) :
    ∀ q, p q := by
  intro q
  induction q using Quot.ind with
  | _ q => cases q with
    | inl a => exact hl a
    | inr b => exact hr b

/-- The value of the new unary operation, in the same tuple convention as
the existing total operations. -/
private def symbolPacket {X Y : Type u} (f : X → Y) : PackedValue.{u} :=
  ⟨(X × PUnit.{u+1}) → Y, fun a => f a.1⟩

/-- The shared fixed structure supplies literal equality of all fixed primitive values. -/
private theorem fixedValues_agree :
    namedValues shared.left (primitiveValues A.model.obj) = namedValues shared.right (primitiveValues B.model.obj) :=
  (primitiveValues_restrict _ _).symm.trans
    ((congrArg primitiveValues (A.fixed.trans B.fixed.symm)).trans (primitiveValues_restrict _ _))

/-- Form the actual primitive table on the quotient of names, using the agreed
fixed values on each generator of the quotient relation. -/
private def gluedValues (H : NativeSymbolValues shared u A B) : PrimitiveValues (shared.comparisonSignature u.onSort) :=
  let l := primitiveValues A.model.obj
  let r := primitiveValues B.model.obj
  let h := fixedValues_agree shared A B
  { carrier := DeclarationAmalgam.desc l.carrier r.carrier (fun f => congrArg (fun v => v.carrier f) h)
    total := Sum.elim (DeclarationAmalgam.desc l.total r.total (fun f => congrArg (fun v => v.total f) h))
      (fun s => symbolPacket (H s))
    relation := DeclarationAmalgam.desc l.relation r.relation (fun f => congrArg (fun v => v.relation f) h)
    partialOp := DeclarationAmalgam.desc l.partialOp r.partialOp (fun f => congrArg (fun v => v.partialOp f) h)
    quantity := DeclarationAmalgam.desc l.quantity r.quantity (fun f => congrArg (fun v => v.quantity f) h) }

/-- The tagged endpoint arities give the same functions on carrier tuples
after mapping every input sort into the common signature. -/
private theorem gluedValues_correct (H : NativeSymbolValues shared u A B) :
    CorrectTypes (gluedValues shared u A B H) := by
  let C := (gluedValues shared u A B H).carrier
  constructor
  · rintro (f | s)
    · refine onAmalgam (p := fun f => ((gluedValues shared u A B H).total (.inl f)).1 =
        (tupleType C (shared.totalArity f).inputs → C (shared.totalArity f).output)) ?_ ?_ f
      · intro x
        exact congrArg (fun t => t → A.model.obj.carrier (P.signature.totalArity x).output) (tupleType_map shared.leftSort C _)
      · intro x
        exact congrArg (fun t => t → B.model.obj.carrier (Q.signature.totalArity x).output) (tupleType_map shared.rightSort C _)
    · rfl
  · apply onAmalgam
    · intro r; exact congrArg Set (tupleType_map shared.leftSort C _)
    · intro r; exact congrArg Set (tupleType_map shared.rightSort C _)
  · apply onAmalgam
    · intro p; exact congrArg (fun t => t → Part (A.model.obj.carrier _)) (tupleType_map shared.leftSort C _)
    · intro p; exact congrArg (fun t => t → Part (B.model.obj.carrier _)) (tupleType_map shared.rightSort C _)
  · apply onAmalgam
    · intro q; exact congrArg (fun t => t → A.model.obj.carrier _) (tupleType_map shared.leftSort C _)
    · intro q; exact congrArg (fun t => t → B.model.obj.carrier _) (tupleType_map shared.rightSort C _)

/-- Reading a unary packet in equal carrier types identifies precisely the
transported component functions. -/
private theorem symbolPacket_eq {X Y X' Y' : Type u} (ex : X = X') (ey : Y = Y')
    (f : X → Y) (g : X' → Y') (h : ∀ x, cast ey (f (cast ex.symm x)) = g x) :
    symbolPacket f = symbolPacket g := by
  cases ex
  cases ey
  exact congrArg symbolPacket (funext h)

/-- Both reducts and the new symbols determine every entry in the entire
comparison table, since every original name comes from one endpoint. -/
private theorem primitiveValues_of_recovers (H : NativeSymbolValues shared u A B)
    (M : Structure (shared.comparisonSignature u.onSort)) (recovers : RecoversNativeSymbols shared u A B H M) :
    primitiveValues M = gluedValues shared u A B H := by
  obtain ⟨el, er, symbols⟩ := recovers
  have l := (primitiveValues_restrict (shared.sourceNames u.onSort) M).symm.trans (congrArg primitiveValues el)
  have r := (primitiveValues_restrict (shared.targetNames u.onSort) M).symm.trans (congrArg primitiveValues er)
  let v := primitiveValues M
  let w := gluedValues shared u A B H
  apply PrimitiveValues.ext
  · funext q
    exact onAmalgam (p := fun x => v.carrier x = w.carrier x)
      (fun s => congrArg (fun a => a.carrier s) l) (fun s => congrArg (fun a => a.carrier s) r) q
  · funext op
    cases op with
    | inl q =>
      exact onAmalgam (p := fun x => v.total (.inl x) = w.total (.inl x))
        (fun f => congrArg (fun a => a.total f) l)
        (fun f => congrArg (fun a => a.total f) r) q
    | inr s =>
      exact symbolPacket_eq (congrArg (fun a => a.carrier s.val) el)
        (congrArg (fun a => a.carrier (u.onSort s.val)) er)
        (fun x => M.total (.inr s) (Assignment.cons x Assignment.empty)) (H s) (symbols s)
  · funext q
    exact onAmalgam (p := fun x => v.relation x = w.relation x)
      (fun f => congrArg (fun a => a.relation f) l)
      (fun f => congrArg (fun a => a.relation f) r) q
  · funext q
    exact onAmalgam (p := fun x => v.partialOp x = w.partialOp x)
      (fun f => congrArg (fun a => a.partialOp f) l)
      (fun f => congrArg (fun a => a.partialOp f) r) q
  · funext q
    exact onAmalgam (p := fun x => v.quantity x = w.quantity x)
      (fun f => congrArg (fun a => a.quantity f) l)
      (fun f => congrArg (fun a => a.quantity f) r) q

/-- The actual comparison signature can be interpreted from every pair of
independent fixed endpoints and arbitrary variable-map values. -/
theorem nativeComparison_amalgamation (H : NativeSymbolValues shared u A B) :
    ∃ M : Structure (shared.comparisonSignature u.onSort),
      RecoversNativeSymbols shared u A B H M := by
  let V := gluedValues shared u A B H
  let M := decodeValues V (gluedValues_correct shared u A B H)
  have values : primitiveValues M = V := primitiveValues_decode V _
  have el : (shared.sourceNames u.onSort).restrict M = A.model.obj :=
    primitiveValues_injective ((primitiveValues_restrict _ M).trans (congrArg (namedValues _) values))
  have er : (shared.targetNames u.onSort).restrict M = B.model.obj :=
    primitiveValues_injective ((primitiveValues_restrict _ M).trans (congrArg (namedValues _) values))
  exact ⟨M, el, er, fun _ _ => rfl⟩

/-- Every assignment of a mapped context comes from the original positions, even
when several sorts map to the same sort. -/
private theorem mappedAssignment_surjective {S T : Type u} (f : S → T) {X : T → Type u}
    {Γ : List S} {Δ : List T} (shape : Γ.map f = Δ) (e : Assignment X Δ) :
    ∃ a : Assignment (X ∘ f) Γ, (shape ▸ a.mapSorts f) = e := by
  cases shape
  refine ⟨⟨fun i => e (i.mapSorts f)⟩, Assignment.ext_mapSorts f ?_⟩
  intro s i
  exact Assignment.mapSorts_apply f _ i

/-- Changing the result sort transports the output of a value graph. -/
private theorem evalTransport {S : Signature.{u}} {Γ : List S.SortType} {s t : S.SortType}
    (M : Structure S) (e : Assignment M.carrier Γ) (h : s = t) (x : Term S Γ t) (v : M.carrier s) :
    (cast (congrArg (Term S Γ) h.symm) x).Evaluates M e v ↔
      x.Evaluates M e (cast (congrArg M.carrier h) v) := by
  cases h
  rfl

/-- Reading a reindexed argument term at every mapped position is equivalent
to reading the original indexed family. -/
private theorem evalNamedArgs {S T : Signature.{u}} (n : SignatureNames S T)
    (M : Structure T) {Γ Λ : List S.SortType} {Δ : List T.SortType} (shape : Λ.map n.onSort = Δ)
    (args : ∀ {s}, Var Λ s → Term S Γ s) (e : Assignment (n.restrict M).carrier Γ)
    (xs : Assignment (n.restrict M).carrier Λ)
    (ih : ∀ {s} (i : Var Λ s) (x : (n.restrict M).carrier s),
      (n.term (args i)).Evaluates M (e.mapSorts n.onSort) x ↔ (args i).Evaluates (n.restrict M) e x) :
    (∀ {s} (i : Var Δ s), (Var.reindex n.onSort (fun j => n.term (args j))
      (cast (congrArg (fun ctx => Var ctx s) shape.symm) i)).Evaluates M (e.mapSorts n.onSort)
        ((shape ▸ xs.mapSorts n.onSort : Assignment M.carrier Δ) i)) ↔
      ∀ {s} (i : Var Λ s), (args i).Evaluates (n.restrict M) e (xs i) := by
  cases shape
  constructor
  · intro h s i
    apply (ih i _).mp
    simpa only [cast_eq, Var.reindex_mapSorts, Assignment.mapSorts_apply] using h (i.mapSorts n.onSort)
  · intro h t j
    refine Var.forall_mapSorts n.onSort (P := fun {_} i =>
      (Var.reindex n.onSort (fun k => n.term (args k)) i).Evaluates M (e.mapSorts n.onSort) (xs.mapSorts n.onSort i)) ?_ j
    intro s i
    simpa only [cast_eq, Var.reindex_mapSorts, Assignment.mapSorts_apply] using (ih i _).mpr (h i)

/-- Replacing names by their actual primitive embeddings agrees with evaluating
every term, including partial applications and strict let bindings, in the reduct. -/
private theorem evalNamedTerm {S T : Signature.{u}} (n : SignatureNames S T) (M : Structure T)
    {Γ : List S.SortType} {s : S.SortType} (t : Term S Γ s) :
    ∀ (e : Assignment (n.restrict M).carrier Γ) (v : (n.restrict M).carrier s),
      (n.term t).Evaluates M (e.mapSorts n.onSort) v ↔ t.Evaluates (n.restrict M) e v := by
  induction t with
  | var i =>
    intro e v
    change (e.mapSorts n.onSort (i.mapSorts n.onSort) = v) ↔ e i = v
    rw [Assignment.mapSorts_apply]
  | app op args ih =>
    intro e v
    let shape := congrArg Arity.inputs (n.operationArity op)
    rw [SignatureNames.term, evalTransport M _ (congrArg Arity.output (n.operationArity op))]
    simp only [Term.evaluates_app_iff]
    constructor
    · rintro ⟨ys, hargs, hg⟩
      obtain ⟨xs, rfl⟩ := mappedAssignment_surjective n.onSort shape ys
      exact ⟨xs, (evalNamedArgs n M shape args e xs (fun i => ih i e)).mp hargs,
        (n.restrict_graph_iff M op xs v).mpr hg⟩
    · rintro ⟨xs, hargs, hg⟩
      exact ⟨shape ▸ xs.mapSorts n.onSort,
        (evalNamedArgs n M shape args e xs (fun i => ih i e)).mpr hargs, (n.restrict_graph_iff M op xs v).mp hg⟩
  | letBind x b hx hb =>
    intro e v
    simp only [SignatureNames.term, Term.evaluates_let_iff]
    exact exists_congr fun z => and_congr (hx e z) (by simpa only [Assignment.mapSorts_cons] using hb (e.cons z) v)

/-- Evaluate one comparison component in a raw model: a prescribed identity
on a fixed sort or the value of the added unary symbol on a variable sort. -/
private noncomputable def rawState (M : Structure (shared.comparisonSignature u.onSort))
    (s : P.signature.SortType) (x : M.carrier (shared.leftSort s)) :
    M.carrier (shared.rightSort (u.onSort s)) := by
  classical
  exact if hs : s ∈ Set.range shared.left.onSort then
    cast (congrArg M.carrier (shared.fixedSort_eq u.onSort compatible s hs)) x
  else M.total (.inr ⟨s, hs⟩) (Assignment.cons x Assignment.empty)

/-- Changing the sort of a term preserves its graph after changing the value's sort. -/
private theorem evalCastAt {S : Signature.{u}} {Γ : List S.SortType} {s t : S.SortType}
    (M : Structure S) (e : Assignment M.carrier Γ) (h : s = t) (x : Term S Γ s) (v : M.carrier s)
    (hx : x.Evaluates M e v) :
    (cast (congrArg (Term S Γ) h) x).Evaluates M e (cast (congrArg M.carrier h) v) := by
  cases h
  exact hx

/-- Applying the written comparison term to a defined value applies its raw component. -/
private theorem evalComparisonAt (M : Structure (shared.comparisonSignature u.onSort))
    {Γ : List shared.SortName} {s : P.signature.SortType} (t : Term (shared.comparisonSignature u.onSort) Γ
      (shared.leftSort s)) (e : Assignment M.carrier Γ) (v : M.carrier (shared.leftSort s))
    (hv : t.Evaluates M e v) :
    (shared.applyComparison u.onSort compatible s t).Evaluates M e (rawState shared u compatible M s v) := by
  classical
  by_cases h : s ∈ Set.range shared.left.onSort
  · simp only [SharedSignature.applyComparison, rawState, dif_pos h]
    exact evalCastAt M e (shared.fixedSort_eq u.onSort compatible s h) t v hv
  · simp only [SharedSignature.applyComparison, rawState, dif_neg h]
    apply (Term.evaluates_app_at (.total (sig := shared.comparisonSignature u.onSort)
      (comparisonSymbol shared u.onSort ⟨s, h⟩)) (Term.argsCons t Term.argsNil) M e
      (Assignment.cons v Assignment.empty) ?_ _).mpr
    · exact (M.graph_total_iff _ _ _).mpr rfl
    · intro q i
      cases i with
      | here => exact hv
      | there j => exact nomatch j

/-- At each source position the written substitution evaluates to the
corresponding comparison-map value. -/
private theorem evalComparisonSubstitution (M : Structure (shared.comparisonSignature u.onSort))
    {Γ : List P.signature.SortType} (xs : Assignment ((shared.sourceNames u.onSort).restrict M).carrier Γ) :
    (shared.comparisonSubstitution u.onSort compatible Γ).EvaluatesAt M (xs.mapSorts shared.leftSort)
      (((xs.map (rawState shared u compatible M)).mapSorts u.onSort).mapSorts shared.rightSort) := by
  let subst := shared.comparisonSubstitution u.onSort compatible Γ
  let args := ((xs.map (rawState shared u compatible M)).mapSorts u.onSort).mapSorts shared.rightSort
  intro q j
  refine Var.forall_mapSorts shared.rightSort (P := fun {_} i =>
    (subst i).Evaluates M (xs.mapSorts shared.leftSort) (args i)) ?_ j
  intro t k
  refine Var.forall_mapSorts u.onSort (P := fun {_} i =>
    (subst (i.mapSorts shared.rightSort)).Evaluates M (xs.mapSorts shared.leftSort) (args (i.mapSorts shared.rightSort))) ?_ k
  intro s i
  dsimp only [subst, args, SharedSignature.comparisonSubstitution]
  simp only [Assignment.mapSorts_apply, Assignment.map_apply]
  apply evalComparisonAt
  exact Assignment.mapSorts_apply shared.leftSort xs i

/-- Evaluation of the source primitive graph followed by its output comparison. -/
private theorem evalComparisonLeft (M : Structure (shared.comparisonSignature u.onSort))
    (op : Operation P.signature)
    (xs : Assignment ((shared.sourceNames u.onSort).restrict M).carrier op.arity.inputs)
    (v : ((shared.sourceNames u.onSort).restrict M).carrier op.arity.output)
    (hv : ((shared.sourceNames u.onSort).restrict M).Graph op xs v) :
    (shared.comparisonLeft u compatible op).Evaluates M (xs.mapSorts shared.leftSort)
      (rawState shared u compatible M _ v) :=
  evalComparisonAt shared u compatible M _ _ _
    ((evalNamedTerm (shared.sourceNames u.onSort) M (SharedSignature.primitiveTerm op) xs v).mpr
      ⟨xs, fun _ => rfl, hv⟩)

/-- The target side of the written equation evaluates the actual translated
term on the comparison values of all arguments. -/
private theorem evalComparisonRight (M : Structure (shared.comparisonSignature u.onSort))
    (op : Operation P.signature)
    (xs : Assignment ((shared.sourceNames u.onSort).restrict M).carrier op.arity.inputs)
    (v : M.carrier (shared.rightSort (u.onSort op.arity.output))) :
    (shared.comparisonRight u compatible op).Evaluates M (xs.mapSorts shared.leftSort) v ↔
      (u.translation.operation op).Evaluates ((shared.targetNames u.onSort).restrict M)
        ((xs.map (rawState shared u compatible M)).mapSorts u.onSort) v :=
  (Term.evaluates_substitute_of_evaluatesAt _ M _ _ _ v (evalComparisonSubstitution shared u compatible M xs)).trans
    (evalNamedTerm (shared.targetNames u.onSort) M (u.translation.operation op) _ v)

/-- Relation and domain translations read the actual substitution in the positive target formula. -/
private theorem holdsComparisonRight (M : Structure (shared.comparisonSignature u.onSort))
    {Γ : List P.signature.SortType} (p : Formula Q.signature (Γ.map u.onSort))
    (xs : Assignment ((shared.sourceNames u.onSort).restrict M).carrier Γ) :
    (((shared.targetNames u.onSort).formula p).substitute (shared.comparisonSubstitution u.onSort compatible Γ)).Holds M
      (xs.mapSorts shared.leftSort) ↔ p.Holds ((shared.targetNames u.onSort).restrict M)
        ((xs.map (rawState shared u compatible M)).mapSorts u.onSort) :=
  (Formula.holds_substitute_of_evaluatesAt _ M _ _ _ (evalComparisonSubstitution shared u compatible M xs)).trans
    (((shared.targetNames u.onSort).restrict_formula_iff M p _).symm)

/-- The comparison equation on a defined operation is precisely the
evaluation of its translation at the image of the known source value. -/
private theorem comparisonEquationAt (M : Structure (shared.comparisonSignature u.onSort))
    (op : Operation P.signature)
    (xs : Assignment ((shared.sourceNames u.onSort).restrict M).carrier op.arity.inputs)
    (v : ((shared.sourceNames u.onSort).restrict M).carrier op.arity.output)
    (hv : ((shared.sourceNames u.onSort).restrict M).Graph op xs v) :
    (Formula.termEq (shared.comparisonLeft u compatible op) (shared.comparisonRight u compatible op)).Holds M
      (xs.mapSorts shared.leftSort) ↔
    (u.translation.operation op).Evaluates ((shared.targetNames u.onSort).restrict M)
      ((xs.map (rawState shared u compatible M)).mapSorts u.onSort) (rawState shared u compatible M _ v) := by
  simp only [Formula.holds_termEq, Term.mem_eval_iff]
  have left := evalComparisonLeft shared u compatible M op xs v hv
  have right := evalComparisonRight shared u compatible M op xs (rawState shared u compatible M _ v)
  constructor
  · rintro ⟨z, hz, hr⟩
    have same := Term.evaluates_unique M _ _ hz left
    exact right.mp (same ▸ hr)
  · intro hr
    exact ⟨_, left, right.mpr hr⟩

/-- The independent set equations before specifying the particular endpoint models. -/
private def rawEquations (L : Structure P.signature) (R : Structure Q.signature)
    (h : ∀ s, L.carrier s → R.carrier (u.onSort s)) : Prop :=
  (∀ (op : Operation P.signature) (xs : Assignment L.carrier op.arity.inputs)
    (y : L.carrier op.arity.output), L.Graph op xs y →
      (u.translation.operation op).Evaluates R ((xs.map h).mapSorts u.onSort) (h _ y)) ∧
  (∀ r (xs : Assignment L.carrier (P.signature.relInputs r)), xs ∈ L.relation r →
    (u.translation.relation r).Holds R ((xs.map h).mapSorts u.onSort)) ∧
  (∀ p (xs : Assignment L.carrier (P.signature.partialArity p).inputs), xs ∈ L.partialDomain p →
    (u.translation.partialDomain p).Holds R ((xs.map h).mapSorts u.onSort))

/-- All six written Laws are equivalent to the three graph, relation and
specified-domain clauses on the two unrestricted endpoint reducts. -/
private theorem rawPreservation (M : Structure (shared.comparisonSignature u.onSort)) :
    (∀ n, (shared.comparisonLaw u compatible n).Holds M) ↔
      rawEquations u ((shared.sourceNames u.onSort).restrict M) ((shared.targetNames u.onSort).restrict M)
        (rawState shared u compatible M) := by
  let L := (shared.sourceNames u.onSort).restrict M
  have rel (r : P.signature.Rel) (xs : Assignment L.carrier (P.signature.relInputs r)) :
      ((shared.sourceNames u.onSort).formula (.atom (.rel r (fun i => i)))).Holds M (xs.mapSorts shared.leftSort) ↔
        xs ∈ L.relation r := ((shared.sourceNames u.onSort).restrict_formula_iff M _ xs).symm
  have dom (p : P.signature.Partial) (xs : Assignment L.carrier (P.signature.partialArity p).inputs) :
      ((shared.sourceNames u.onSort).formula (.atom (.domain p (fun i => i)))).Holds M (xs.mapSorts shared.leftSort) ↔
        xs ∈ L.partialDomain p := ((shared.sourceNames u.onSort).restrict_formula_iff M _ xs).symm
  constructor
  · intro holds
    refine ⟨?_, ?_, ?_⟩
    · intro op xs y hy
      apply (comparisonEquationAt shared u compatible M op xs y hy).mp
      cases op with
      | total f => exact holds (.total f) _ True.intro
      | quantity q => exact holds (.quantity q) _ True.intro
      | partialOp p =>
        obtain ⟨hp, _⟩ := (L.graph_partial_iff p xs y).mp hy
        exact holds (.partialValue p) _ ((dom p xs).mpr hp)
    · intro r xs hr
      exact (holdsComparisonRight shared u compatible M _ xs).mp (holds (.relation r) _ ((rel r xs).mpr hr))
    · intro p xs hp
      exact (holdsComparisonRight shared u compatible M _ xs).mp (holds (.domain p) _ ((dom p xs).mpr hp))
  · rintro ⟨hOp, hRel, hDom⟩
    have total (f : P.signature.Total) : (shared.totalComparisonLaw u compatible f).Holds M := by
      intro e _
      obtain ⟨xs, rfl⟩ := mappedAssignment_surjective shared.leftSort rfl e
      have hv := (L.graph_total_iff f xs _).mpr rfl
      exact (comparisonEquationAt shared u compatible M (.total f) xs _ hv).mpr (hOp (.total f) xs _ hv)
    intro n
    cases n with
    | total f => exact total f
    | observation o _ => exact total o
    | quantity q =>
      intro e _
      obtain ⟨xs, rfl⟩ := mappedAssignment_surjective shared.leftSort rfl e
      have hv := (L.graph_quantity_iff q xs _).mpr rfl
      exact (comparisonEquationAt shared u compatible M (.quantity q) xs _ hv).mpr (hOp (.quantity q) xs _ hv)
    | partialValue p =>
      intro e hp
      obtain ⟨xs, rfl⟩ := mappedAssignment_surjective shared.leftSort rfl e
      have hv := (L.graph_partial_iff p xs _).mpr ⟨(dom p xs).mp hp, rfl⟩
      exact (comparisonEquationAt shared u compatible M (.partialOp p) xs _ hv).mpr (hOp (.partialOp p) xs _ hv)
    | domain p =>
      intro e hp
      obtain ⟨xs, rfl⟩ := mappedAssignment_surjective shared.leftSort rfl e
      exact (holdsComparisonRight shared u compatible M _ xs).mpr (hDom p xs ((dom p xs).mp hp))
    | relation r =>
      intro e hr
      obtain ⟨xs, rfl⟩ := mappedAssignment_surjective shared.leftSort rfl e
      exact (holdsComparisonRight shared u compatible M _ xs).mpr (hRel r xs ((rel r xs).mp hr))

/-- Transporting both endpoint structures transports the three clauses
coordinatewise along precisely the induced carrier equalities. -/
private theorem rawEquations_congr {L L' : Structure P.signature} {R R' : Structure Q.signature}
    (el : L = L') (er : R = R') (h : ∀ s, L.carrier s → R.carrier (u.onSort s))
    (g : ∀ s, L'.carrier s → R'.carrier (u.onSort s))
    (hg : ∀ s x, cast (congrArg (fun X => X.carrier (u.onSort s)) er)
      (h s (cast (congrArg (fun X => X.carrier s) el).symm x)) = g s x) :
    rawEquations u L R h ↔ rawEquations u L' R' g := by
  cases el
  cases er
  have same : h = g := funext fun s => funext (hg s)
  rw [same]

/-- Construction 7.5's six actual written preservation Laws are exactly the
translated primitive graph, relation and domain equations of the set mode. -/
theorem nativeComparison_preservation_iff (H : NativeSymbolValues shared u A B)
    (M : Structure (shared.comparisonSignature u.onSort))
    (recovers : RecoversNativeSymbols shared u A B H M) :
    (∀ name, (shared.comparisonLaw u compatible name).Holds M) ↔
      SetComparisonEquations u A.model B.model
        (nativeStateMap shared u compatible A B H) := by
  obtain ⟨el, er, symbols⟩ := recovers
  refine (rawPreservation shared u compatible M).trans
    (rawEquations_congr u el er (rawState shared u compatible M) (nativeStateMap shared u compatible A B H) ?_)
  intro s x
  classical
  by_cases hs : s ∈ Set.range shared.left.onSort
  · simp only [rawState, nativeStateMap, dif_pos hs, cast_cast]
  · simpa only [rawState, nativeStateMap, dif_neg hs] using symbols ⟨s, hs⟩ x

/-- The syntax side of the strict-endpoint fiber in Theorem 7.6 is an actual
model of the shared comparison theory, with its independently fixed reducts. -/
structure NativeSyntaxRealization where
  /-- A model of the actual endpoint and comparison Laws. -/
  model : Model (shared.comparisonTheory u compatible)
  /-- The source reduct is the selected independent model. -/
  sourceEq : (shared.sourceNames u.onSort).restrict model.obj = A.model.obj
  /-- The target reduct is the selected independent model. -/
  targetEq : (shared.targetNames u.onSort).restrict model.obj = B.model.obj

/-- The fixed sort condition on the full semantic Hom set. -/
def NativeHomFixes (h : A.model ⟶ u.pullbackModel B.model) : Prop :=
  ∀ (s : P.signature.SortType) (hs : s ∈ Set.range shared.left.onSort)
    (x : A.model.obj.carrier s), h.hom.onSort s x =
      cast (nativeFixedCarrierEq shared u compatible A B s hs) x

/-- Read the values of the actual added unary symbols from a syntax model,
using its specified endpoint reduct equalities. -/
def nativeSyntaxValues (M : NativeSyntaxRealization shared u compatible A B) :
    NativeSymbolValues shared u A B :=
  fun s x => cast (congrArg (fun X => X.carrier (u.onSort s.val)) M.targetEq)
    (M.model.obj.total (.inr s) (Assignment.cons
      (cast (congrArg (fun X => X.carrier s.val) M.sourceEq).symm x) Assignment.empty))

/-- The value at a variable sort evaluates its named unary symbol in the original comparison model,
using the two specified endpoint identifications. -/
theorem nativeSyntaxValues_apply (M : NativeSyntaxRealization shared u compatible A B)
    (s : shared.VariableSort) (x : A.model.obj.carrier s.val) :
    nativeSyntaxValues shared u compatible A B M s x =
      cast (congrArg (fun X => X.carrier (u.onSort s.val)) M.targetEq)
        (M.model.obj.total (.inr s) (Assignment.cons
          (cast (congrArg (fun X => X.carrier s.val) M.sourceEq).symm x) Assignment.empty)) := rfl

/-- The syntax model recovers its own independently fixed endpoints and
exactly the comparison-symbol values just read. -/
theorem nativeSyntaxValues_recovers (M : NativeSyntaxRealization shared u compatible A B) :
    RecoversNativeSymbols shared u A B (nativeSyntaxValues shared u compatible A B M) M.model.obj :=
  ⟨M.sourceEq, M.targetEq, fun _ _ => rfl⟩

/-- Every syntax model satisfies the primitive translated equations, because
its actual written comparison Laws hold. -/
theorem nativeSyntaxValues_preserves (M : NativeSyntaxRealization shared u compatible A B) :
    SetComparisonEquations u A.model B.model
      (nativeStateMap shared u compatible A B (nativeSyntaxValues shared u compatible A B M)) := by
  exact (nativeComparison_preservation_iff shared u compatible A B _ M.model.obj
    (nativeSyntaxValues_recovers shared u compatible A B M)).mp
      (fun n => M.model.property (.inr (.inr n)))

/-- The primitive readout into the full semantic Hom set is an explicit
evaluation of the actual new symbols, followed by graph reconstruction. -/
noncomputable def nativeSyntaxReadout (M : NativeSyntaxRealization shared u compatible A B) :
    {h : A.model ⟶ u.pullbackModel B.model // NativeHomFixes shared u compatible A B h} :=
  ⟨setMixedReadout u A.model B.model
    ⟨nativeStateMap shared u compatible A B (nativeSyntaxValues shared u compatible A B M),
      nativeSyntaxValues_preserves shared u compatible A B M⟩, by
    intro s hs x
    simp only [setMixedReadout_onSort, nativeStateMap, dif_pos hs]⟩

section

variable {shared u compatible A B}

/-- The readout on a shared sort is the transported identity of the fixed carrier. -/
theorem nativeSyntaxReadout_fixed (M : NativeSyntaxRealization shared u compatible A B)
    (s : P.signature.SortType) (fixed : s ∈ Set.range shared.left.onSort) (x : A.model.obj.carrier s) :
    (nativeSyntaxReadout shared u compatible A B M).val.hom.onSort s x =
      cast (nativeFixedCarrierEq shared u compatible A B s fixed) x :=
  (nativeSyntaxReadout shared u compatible A B M).property s fixed x

/-- The readout on a variable sort is the value of the corresponding unary symbol of the written model. -/
theorem nativeSyntaxReadout_variable (M : NativeSyntaxRealization shared u compatible A B)
    (s : P.signature.SortType) (variableSort : s ∉ Set.range shared.left.onSort) (x : A.model.obj.carrier s) :
    (nativeSyntaxReadout shared u compatible A B M).val.hom.onSort s x =
      nativeSyntaxValues shared u compatible A B M ⟨s, variableSort⟩ x :=
  nativeStateMap_variable shared u compatible A B (nativeSyntaxValues shared u compatible A B M) s variableSort x

end

/-- Theorem 7.6's actual primitive readout is both injective and surjective. -/
theorem nativeSyntaxReadout_bijective :
    Function.Bijective (nativeSyntaxReadout shared u compatible A B) := by
  constructor
  · intro X Y eq
    have symbols : nativeSyntaxValues shared u compatible A B X = nativeSyntaxValues shared u compatible A B Y := by
      funext s x
      have same := congrArg (fun f => (f : A.model ⟶ u.pullbackModel B.model).hom.onSort s.val x)
        (congrArg Subtype.val eq)
      simpa only [nativeSyntaxReadout, setMixedReadout_onSort, nativeStateMap, dif_neg s.property] using same
    have vx := primitiveValues_of_recovers shared u A B _ _ (nativeSyntaxValues_recovers shared u compatible A B X)
    have vy := primitiveValues_of_recovers shared u A B _ _ (nativeSyntaxValues_recovers shared u compatible A B Y)
    have raw := primitiveValues_injective (vx.trans ((congrArg (gluedValues shared u A B) symbols).trans vy.symm))
    rcases X with ⟨⟨mx, hx⟩, xl, xr⟩
    rcases Y with ⟨⟨my, hy⟩, yl, yr⟩
    change mx = my at raw
    cases raw
    rfl
  · rintro ⟨h, fixes⟩
    let H : NativeSymbolValues shared u A B := fun s => h.hom.onSort s.val
    have full : nativeStateMap shared u compatible A B H = h.hom.onSort := by
      funext s x
      classical
      by_cases hs : s ∈ Set.range shared.left.onSort
      · simpa only [nativeStateMap, dif_pos hs] using (fixes s hs x).symm
      · simp only [nativeStateMap, dif_neg hs, H]
    obtain ⟨M, realizes⟩ := nativeComparison_amalgamation shared u A B H
    have equations : SetComparisonEquations u A.model B.model (nativeStateMap shared u compatible A B H) :=
      full.symm ▸ (setMixedOfHom u A.model B.model h).property
    have cmp := (nativeComparison_preservation_iff shared u compatible A B H M realizes).mpr equations
    obtain ⟨el, er, symbols⟩ := realizes
    have lawful : (shared.comparisonTheory u compatible).Holds M := by
      rintro (l | l | n)
      · apply ((shared.sourceNames u.onSort).restrict_law_iff M _).mp
        rw [el]
        exact A.model.property l
      · apply ((shared.targetNames u.onSort).restrict_law_iff M _).mp
        rw [er]
        exact B.model.property l
      · exact cmp n
    let X : NativeSyntaxRealization shared u compatible A B := ⟨⟨M, lawful⟩, el, er⟩
    refine ⟨X, Subtype.ext (Model.hom_ext ?_)⟩
    have vals : nativeSyntaxValues shared u compatible A B X = H := funext fun s => funext (symbols s)
    intro s x
    change nativeStateMap shared u compatible A B (nativeSyntaxValues shared u compatible A B X) s x = _
    rw [vals, full]

/-- Theorem 7.6 in the set realization, now directly comparing the actual
written comparison theory with every semantic arrow and its shared identity
components. No formula-preservation conclusion is supplied as an input. -/
noncomputable def nativeSyntax_fullHom_equivalence :
    NativeSyntaxRealization shared u compatible A B ≃
      {h : A.model ⟶ u.pullbackModel B.model // NativeHomFixes shared u compatible A B h} :=
  Equiv.ofBijective (nativeSyntaxReadout shared u compatible A B)
    (nativeSyntaxReadout_bijective shared u compatible A B)

end SHIGURE.SemanticChanges
