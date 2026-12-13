import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheoryLaw
import Formal.SHIGURE.Part1.ContextSelectedVocabulary

/-! # Exact primitive support of an arithmetic equation

## Implementation notes

The ambient input list includes even unused variables. Every subterm has
either the output sort or a sort forced by an operation profile. Closing
the input and result sorts together with the occurring primitive names
therefore suffices. Selection below reconstructs each of the six kinds
of term with its original positions in that least context.
-/

universe u
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open RealizationFamilies DeclarationContext

variable {k : Type u} {P : PrimitivePresentation.{u}} {Γ : List P.signature.SortType}
  {s : P.signature.SortType} {U : DeclarationContext P}

/-- Exactly the operation and quantity names occurring in the polynomial syntax. -/
def symbols : ∀ {s}, PolynomialTerm k P.signature Γ s → Set (Declaration P)
  | _, .var _ | _, .zero _ => ∅
  | _, .total f a => insert (.total f) (⋃ i, symbols (a i))
  | _, .quantity q a => insert (.quantity q) (⋃ i, symbols (a i))
  | _, .add x y => symbols x ∪ symbols y
  | _, .smul _ x => symbols x

/-- Read the input list, result sort and all primitive names on both sides. -/
def names (e : ArithmeticEquation k P.signature) : Set (Declaration P) :=
  Declaration.sorts e.1 ∪ insert (.sort e.2.1)
    (symbols e.2.2.left ∪ symbols e.2.2.right)

/-- Definition 3.1 support construction. Close the input and result sorts together with both sides'
primitive names to permit typed selection of the equation. -/
def support (e : ArithmeticEquation k P.signature) : DeclarationContext P :=
  closure (names e)

/-- Inclusion of the support is precisely retention of the occurrences. -/
theorem support_le_iff (e : ArithmeticEquation k P.signature) :
    support e ≤ U ↔ names e ⊆ U.declarations :=
  closure_le_iff

/-- Select every argument using the original arity and the same variable position. -/
def selectTerm (ctx : Declaration.sorts Γ ⊆ U.declarations) :
    ∀ {s} (x : PolynomialTerm k P.signature Γ s)
      (hs : Declaration.sort s ∈ U.declarations),
      symbols x ⊆ U.declarations →
        PolynomialTerm k (Selected.signature U) (Selected.context Γ ctx) ⟨s, hs⟩
  | _, .var i, _, _ => .var (Selected.selectVar ctx i)
  | _, .zero _, _, _ => .zero _
  | _, .add x y, hs, h => .add
      (selectTerm ctx x hs (fun _ hx => h (.inl hx)))
      (selectTerm ctx y hs (fun _ hy => h (.inr hy)))
  | _, .smul r x, hs, h => .smul r (selectTerm ctx x hs h)
  | _, .total f a, _, h =>
    let hf : Declaration.total f ∈ U.declarations := h (Set.mem_insert _ _)
    let keep := operationInputs (U := U) (.total f) (Declaration.ofOperation_total_mem f hf)
    PolynomialTerm.total (sig := Selected.signature U) ⟨f, hf⟩ fun i =>
      let j := Selected.ambientVar keep i.2
      selectTerm ctx (a ⟨_, j⟩) i.1.property
        (fun _ hx => h (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨_, j⟩, hx⟩)))
  | _, .quantity q a, _, h =>
    let hq : Declaration.quantity q ∈ U.declarations := h (Set.mem_insert _ _)
    let keep := operationInputs (U := U) (.quantity q) (Declaration.ofOperation_quantity_mem q hq)
    PolynomialTerm.quantity (sig := Selected.signature U) ⟨q, hq⟩ fun i =>
      let j := Selected.ambientVar keep i.2
      selectTerm ctx (a ⟨_, j⟩) i.1.property
        (fun _ hx => h (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨_, j⟩, hx⟩)))

/-- Restrict an arbitrary ambient equation, without a user-supplied support or term family. -/
def select (e : ArithmeticEquation k P.signature) (h : names e ⊆ U.declarations) :
    ArithmeticEquation k (Selected.signature U) :=
  let ctx : Declaration.sorts e.1 ⊆ U.declarations := fun _ ha => h (.inl ha)
  let hs : Declaration.sort e.2.1 ∈ U.declarations := h (.inr (Set.mem_insert _ _))
  ⟨Selected.context e.1 ctx, ⟨e.2.1, hs⟩,
    selectTerm ctx e.2.2.left hs (fun _ hx => h (.inr (Set.mem_insert_of_mem _ (.inl hx)))),
    selectTerm ctx e.2.2.right hs (fun _ hx => h (.inr (Set.mem_insert_of_mem _ (.inr hx))))⟩

end SHIGURE.PolynomialRealizations.ArithmeticSupport
