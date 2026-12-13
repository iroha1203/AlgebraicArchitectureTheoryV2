import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSupport
import Formal.SHIGURE.Part1.ContextSelectedStructures

/-! # Evaluation on any structure agreeing on the retained names

The ambient structure need not satisfy any forgotten axiom. Comparisons
use the actual equivalences of carriers, with the argument lists of the
original operations, even at repeated sorts and nullary operations.
-/

universe u
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open RealizationFamilies DeclarationContext Selected

variable {k : Type u} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {A : Structure P.signature} {B : Structure (signature U)}

/-- Agreement of primitive values and the three carrier operations on retained names. -/
structure Matches (M : CarrierArithmetic k A) (N : CarrierArithmetic k B)
    (e : CarrierEquiv U A.carrier B.carrier) : Prop where
  total : ∀ (f : P.signature.Total) (h : Declaration.total f ∈ U.declarations) x,
    e _ (operationOutput (.total f) (Declaration.ofOperation_total_mem f h)) (A.total f x) =
      B.total ⟨f, h⟩ (selectAssignment e
        (operationInputs (.total f) (Declaration.ofOperation_total_mem f h)) x)
  quantity : ∀ (q : P.signature.Quantity) (h : Declaration.quantity q ∈ U.declarations) x,
    e _ (operationOutput (.quantity q) (Declaration.ofOperation_quantity_mem q h)) (A.quantity q x) =
      B.quantity ⟨q, h⟩ (selectAssignment e
        (operationInputs (.quantity q) (Declaration.ofOperation_quantity_mem q h)) x)
  zero : ∀ s h, e s h (M.zero s) = N.zero ⟨s, h⟩
  add : ∀ s h x y, e s h (M.add s x y) = N.add ⟨s, h⟩ (e s h x) (e s h y)
  scale : ∀ s h c x, e s h (M.scale s c x) = N.scale ⟨s, h⟩ c (e s h x)

namespace Matches

variable {M : CarrierArithmetic k A} {N : CarrierArithmetic k B}
  {e : CarrierEquiv U A.carrier B.carrier} (m : Matches M N e)

include m

/-- Each retained term evaluates to the same value via the actual carrier equivalence. -/
theorem value {Γ : List P.signature.SortType} {s : P.signature.SortType}
    (p : PolynomialTerm k P.signature Γ s) (ctx : Declaration.sorts Γ ⊆ U.declarations)
    (hs : Declaration.sort s ∈ U.declarations) (hp : symbols p ⊆ U.declarations)
    (x : Assignment A.carrier Γ) :
    e s hs (M.value x p) =
      N.value (selectAssignment e ctx x) (ArithmeticSupport.selectTerm ctx p hs hp) := by
  induction p with
  | var i => exact (selectAssignment_selectVar e ctx x i).symm
  | zero t => exact m.zero t hs
  | add a b ia ib =>
    rw [CarrierArithmetic.value, m.add]
    exact congrArg₂ (N.add _) (ia hs (fun _ ha => hp (.inl ha)))
      (ib hs (fun _ hb => hp (.inr hb)))
  | smul r a ia =>
    rw [CarrierArithmetic.value, m.scale]
    exact congrArg (N.scale _ r) (ia hs hp)
  | total f a ih =>
    have hf : Declaration.total f ∈ U.declarations := hp (Set.mem_insert _ _)
    refine (m.total f hf ⟨fun {t} i => M.value x (a ⟨t, i⟩)⟩).trans ?_
    apply congrArg (B.total ⟨f, hf⟩)
    apply Assignment.ext
    intro t i
    exact ih ⟨_, ambientVar (operationInputs (.total f) (Declaration.ofOperation_total_mem f hf)) i⟩
      t.property (fun _ hx => hp (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨_, hx⟩)))
  | quantity q a ih =>
    have hq : Declaration.quantity q ∈ U.declarations := hp (Set.mem_insert _ _)
    refine (m.quantity q hq ⟨fun {t} i => M.value x (a ⟨t, i⟩)⟩).trans ?_
    apply congrArg (B.quantity ⟨q, hq⟩)
    apply Assignment.ext
    intro t i
    exact ih ⟨_, ambientVar (operationInputs (.quantity q)
      (Declaration.ofOperation_quantity_mem q hq)) i⟩ t.property (fun _ hx => hp (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨_, hx⟩)))

/-- Satisfaction is equivalent because all selected assignments have ambient preimages. -/
theorem satisfies (l : ArithmeticEquation k P.signature) (h : names l ⊆ U.declarations) :
    M.Satisfies l.2.2 ↔ N.Satisfies (ArithmeticSupport.select l h).2.2 := by
  let ctx : Declaration.sorts l.1 ⊆ U.declarations := fun _ ha => h (.inl ha)
  let hs : Declaration.sort l.2.1 ∈ U.declarations := h (.inr (Set.mem_insert _ _))
  have test (x : Assignment A.carrier l.1) :
      M.value x l.2.2.left = M.value x l.2.2.right ↔
      N.value (selectAssignment e ctx x) (ArithmeticSupport.select l h).2.2.left =
      N.value (selectAssignment e ctx x) (ArithmeticSupport.select l h).2.2.right := by
    rw [← (e _ hs).injective.eq_iff, m.value l.2.2.left ctx hs
      (fun _ hx => h (.inr (Set.mem_insert_of_mem _ (.inl hx)))),
      m.value l.2.2.right ctx hs (fun _ hx => h (.inr (Set.mem_insert_of_mem _ (.inr hx))))]
    rfl
  constructor
  · intro v y
    have a := (test (ambientAssignment e ctx y)).mp (v _)
    rw [selectAssignment_ambientAssignment] at a
    exact a
  · exact fun v x => (test x).mpr (v _)

end Matches
end SHIGURE.PolynomialRealizations.ArithmeticSupport
