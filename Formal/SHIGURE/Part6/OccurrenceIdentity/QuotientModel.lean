import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextCongruence
import Formal.SHIGURE.Part1.StructureCategory

/-! # Quotient operations in Theorem 17.6

## Implementation notes

Take a representative independently at each typed position. This works for
empty sorts because it never chooses a point outside a given equivalence class.
The resulting structure is defined before testing soundness. The commutation
and reflection theorems establish independence from the representatives.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {A : Structure σ} {E : σ.SortType → Type u}

/-- Lift an actual tuple in the product of quotients. -/
noncomputable def liftTuple (θ : ∀ s, Setoid (E s)) {Γ : List σ.SortType}
    (x : Assignment (fun s => Quotient (θ s)) Γ) : Assignment E Γ :=
  ⟨fun i => Quotient.out (x i)⟩

/-- The product projection covers the entire quotient context, including empty products. -/
theorem project_liftTuple (θ : ∀ s, Setoid (E s)) {Γ : List σ.SortType}
    (x : Assignment (fun s => Quotient (θ s)) Γ) : project θ (liftTuple θ x) = x :=
  Assignment.ext fun i => Quotient.out_eq (x i)

/-- The actual Chapter 1 structure obtained by evaluating on representatives. -/
noncomputable def quotientModel (A : Structure σ) (θ : ∀ s, Setoid (A.carrier s)) :
    Structure σ where
  carrier := fun s => Quotient (θ s)
  total := fun f x => Quotient.mk _ (A.total f (liftTuple θ x))
  relation := fun r x => liftTuple θ x ∈ A.relation r
  partialDomain := fun p x => liftTuple θ x ∈ A.partialDomain p
  partialValue := fun p x => Quotient.mk _ (A.partialValue p ⟨liftTuple θ x.val, x.property⟩)
  quantity := fun q x => Quotient.mk _ (A.quantity q (liftTuple θ x))

namespace Complete

variable {D : Complete A} {θ : ∀ s, Setoid (A.carrier s)}
  (h : D.vocabulary.Sound D.system θ)

include h

/-- Coordinates of a lifted projected tuple agree with all generated contexts. -/
theorem related_lift {Γ : List σ.SortType} (x : Assignment A.carrier Γ) :
    Related D.vocabulary.agreement x (liftTuple θ (project θ x)) :=
  fun s i => (h.bounds s _ _).2 ((project_eq_iff θ _ _).mp
    (project_liftTuple θ (project θ x)).symm i)

/-- Quotient evaluation of relations reflects as well as preserves truth. -/
theorem quotient_relation_iff (r : σ.Rel) (x : Assignment A.carrier (σ.relInputs r)) :
    project θ x ∈ (quotientModel A θ).relation r ↔ x ∈ A.relation r :=
  (D.agreement_relation_iff r (related_lift h x)).symm

/-- The domain in the quotient is precisely the image of the original domain. -/
theorem quotient_domain_iff (p : σ.Partial) (x : Assignment A.carrier (σ.partialArity p).inputs) :
    project θ x ∈ (quotientModel A θ).partialDomain p ↔ x ∈ A.partialDomain p :=
  (D.agreement_domain_iff p (related_lift h x)).symm

/-- Functionality identifies the original and representative outputs. -/
theorem quotient_output (e : Operation σ) (x : Assignment A.carrier e.arity.inputs)
    {a b} (ha : A.Graph e x a) (hb : A.Graph e (liftTuple θ (project θ x)) b) :
    Quotient.mk (θ e.arity.output) a = Quotient.mk (θ e.arity.output) b := by
  apply Quotient.sound
  exact h.1.2.1 e (.cons a x) (.cons b (liftTuple θ (project θ x))) ⟨rfl, ha⟩ ⟨rfl, hb⟩
    ((project_eq_iff θ _ _).mp (project_liftTuple θ (project θ x)).symm)

omit h in
/-- The quotient map as a semantic arrow of Chapter 1, for every sound family. -/
noncomputable def quotientMap (hs : D.vocabulary.Sound D.system θ) :
    StructureMap A (quotientModel A θ) where
  onSort := fun s => Quotient.mk (θ s)
  total_comm := fun f x => quotient_output hs (.total f) x
    ((A.graph_total_iff _ _ _).mpr rfl) ((A.graph_total_iff _ _ _).mpr rfl)
  relation_mem := fun r x => (quotient_relation_iff hs r x).mpr
  partial_mem := fun p x => (quotient_domain_iff hs p x).mpr
  partial_comm := fun p x => quotient_output hs (.partialOp p) x.val
    ⟨x.property, rfl⟩ ⟨(quotient_domain_iff hs p x.val).mpr x.property, rfl⟩
  quantity_comm := fun q x => quotient_output hs (.quantity q) x
    ((A.graph_quantity_iff _ _ _).mpr rfl) ((A.graph_quantity_iff _ _ _).mpr rfl)

/-- Quotient domains are reflected in the sense of Chapter 1. -/
theorem reflects_domains : (quotientMap h).ReflectsDomains :=
  fun p x => (quotient_domain_iff h p x).mp

/-- Quotient relations are reflected in the sense of Chapter 1. -/
theorem reflects_relations : (quotientMap h).ReflectsRelations :=
  fun r x => (quotient_relation_iff h r x).mp

end Complete
end SHIGURE.Occurrence
