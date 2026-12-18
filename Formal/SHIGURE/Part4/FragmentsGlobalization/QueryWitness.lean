import Formal.SHIGURE.Part4.FragmentsGlobalization.QuerySupport

/-! # Every positive verification has finite support in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}
  {Γ : List sig.SortType}

/-- The references of a conjunction are combined. A disjunction uses
one branch and the existential case uses the one chosen witness. -/
theorem finite_witness (R : Facts (sig := sig) X) (p : Formula sig Γ) (e : Assignment X Γ)
    (h : verified R p e) :
    ∃ S, Set.Finite S ∧ ∀ T, Keeps R T S → verified T p e := by
  induction p with
  | atom a => exact atom_support R e a h
  | truth => exact ⟨∅,Set.finite_empty,fun _ _ => trivial⟩
  | falsehood => exact False.elim h
  | conj p q ih jh =>
    obtain ⟨A,ha,fa⟩ := ih e h.1
    obtain ⟨B,hb,fb⟩ := jh e h.2
    exact ⟨A ∪ B,ha.union hb,fun T k =>
      ⟨fa T (fun x hx => k x (Or.inl hx)),fb T (fun x hx => k x (Or.inr hx))⟩⟩
  | disj p q ih jh =>
    rcases h with hp | hq
    · obtain ⟨S,hs,f⟩ := ih e hp
      exact ⟨S,hs,fun T k => Or.inl (f T k)⟩
    · obtain ⟨S,hs,f⟩ := jh e hq
      exact ⟨S,hs,fun T k => Or.inr (f T k)⟩
  | ex p ih =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨S,hs,f⟩ := ih (.cons x e) hx
    exact ⟨S,hs,fun T k => ⟨x,f T k⟩⟩

end SHIGURE.Queries
