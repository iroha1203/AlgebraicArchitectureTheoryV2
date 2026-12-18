import Formal.SHIGURE.Part6.ObservationRevision.Endpoints
import Mathlib.Data.Set.Prod
import Mathlib.Logic.Equiv.Prod

/-! # Product decomposition across the invalidation cone (Theorem 19.4)

## Implementation notes

The factors test the constraints of one block on every full extension
of a partial assignment. This avoids choosing default values in possibly
empty coordinate domains. Support dependence lets us check one extension
when it is available. We assign every empty support to the inside, since
a changed constant constraint need not occur at both endpoints. This
gives the factorization even for inconsistent endpoints. Nonemptiness
enters when projecting away the inside factor.
-/

namespace SHIGURE.Observation.Revision.Endpoint

universe u v
variable {ι : Type u} {X : ι → Type v} (P Q : Endpoint X)

/-- The inner factor of Theorem 19.4, including every rule with empty support. -/
def inside (C : Set ι) : Set ((i : C) → X i) :=
  {b | ∀ x : (i : ι) → X i, C.restrict x = b →
    (∀ c ∈ P.rules, c.support ⊆ C → c.test x) ∧
    ∀ i ∈ C, ∀ y, P.specified i = some y → x i = y}

/-- The outer factor of Theorem 19.4 uses the nonempty supports off the cone. -/
def outside (C : Set ι) : Set ((i : ↥Cᶜ) → X i) :=
  {u | ∀ x : (i : ι) → X i, Cᶜ.restrict x = u →
    (∀ c ∈ P.rules, c.support.Nonempty → c.support ⊆ Cᶜ → c.test x) ∧
    ∀ i ∈ Cᶜ, ∀ y, P.specified i = some y → x i = y}

/-- Support dependence in Setting 19.3 reduces the tests for `inside` to one extension. -/
theorem restrict_mem_inside_iff (hl : P.Local) (C : Set ι) (x : (i : ι) → X i) :
    C.restrict x ∈ P.inside C ↔
    (∀ c ∈ P.rules, c.support ⊆ C → c.test x) ∧
    ∀ i ∈ C, ∀ y, P.specified i = some y → x i = y := by
  refine ⟨fun h => h x rfl, fun h z he => ⟨?_, ?_⟩⟩
  · intro c hc hs
    rw [hl c hc (x := z) (y := x) fun i hi => congrFun he ⟨i, hs hi⟩]
    exact h.1 c hc hs
  · exact fun i hi y hy => (congrFun he ⟨i, hi⟩).trans (h.2 i hi y hy)

/-- Support dependence in Setting 19.3 reduces the tests for `outside` to one extension. -/
theorem restrict_mem_outside_iff (hl : P.Local) (C : Set ι) (x : (i : ι) → X i) :
    Cᶜ.restrict x ∈ P.outside C ↔
    (∀ c ∈ P.rules, c.support.Nonempty → c.support ⊆ Cᶜ → c.test x) ∧
    ∀ i ∈ Cᶜ, ∀ y, P.specified i = some y → x i = y := by
  refine ⟨fun h => h x rfl, fun h z he => ⟨?_, ?_⟩⟩
  · intro c hc hn hs
    rw [hl c hc (x := z) (y := x) fun i hi => congrFun he ⟨i, hs hi⟩]
    exact h.1 c hc hn hs
  · exact fun i hi y hy => (congrFun he ⟨i, hi⟩).trans (h.2 i hi y hy)

/-- The change seed of Setting 19.3 forces equality of the outer factors. -/
theorem outside_eq : P.outside (P.region Q) = Q.outside (P.region Q) := by
  ext u
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply and_congr
  · constructor
    · rintro h c hc ⟨i, hi⟩ hs
      exact h c ((P.common Q hi (hs hi)).mpr hc) ⟨i, hi⟩ hs
    · rintro h c hc ⟨i, hi⟩ hs
      exact h c ((P.common Q hi (hs hi)).mp hc) ⟨i, hi⟩ hs
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [P.specified_eq Q hi]

/-- A support partition as in (19.2) gives a product for one endpoint. -/
theorem solutions_product_of_split (hl : P.Local) (C : Set ι)
    (hs : ∀ c ∈ P.rules, c.support ⊆ C ∨ c.support ⊆ Cᶜ) :
    (fun x => (C.restrict x, Cᶜ.restrict x)) '' P.solutions =
      P.inside C ×ˢ P.outside C := by
  classical
  apply (Set.eq_preimage_iff_image_eq
    (Equiv.piEquivPiSubtypeProd (· ∈ C) X).bijective).mp
  ext x
  change x ∈ P.solutions ↔ C.restrict x ∈ P.inside C ∧ Cᶜ.restrict x ∈ P.outside C
  rw [P.mem_solutions, P.restrict_mem_inside_iff hl, P.restrict_mem_outside_iff hl]
  constructor
  · exact fun h => ⟨⟨fun c hc _ => h.1 c hc, fun i _ => h.2 i⟩,
      ⟨fun c hc _ _ => h.1 c hc, fun i _ => h.2 i⟩⟩
  · rintro ⟨hin, hout⟩
    constructor
    · intro c hc
      by_cases h : c.support ⊆ C
      · exact hin.1 c hc h
      · obtain ⟨i, hi, _⟩ := Set.not_subset.mp h
        exact hout.1 c hc ⟨i, hi⟩ ((hs c hc).resolve_left h)
    · intro i
      by_cases hi : i ∈ C
      · exact hin.2 i hi
      · exact hout.2 i hi

variable (hl : P.Local) (hk : Q.Local)
include hl hk

/-- Theorem 19.4 decomposes both solution sets with a single exterior factor. -/
theorem solutions_product :
    (fun x => ((P.region Q).restrict x, (P.region Q)ᶜ.restrict x)) '' P.solutions =
      P.inside (P.region Q) ×ˢ P.outside (P.region Q) ∧
    (fun x => ((P.region Q).restrict x, (P.region Q)ᶜ.restrict x)) '' Q.solutions =
      Q.inside (P.region Q) ×ˢ P.outside (P.region Q) := by
  constructor
  · exact P.solutions_product_of_split hl _ fun _ hc => P.split Q (Or.inl hc)
  · rw [P.outside_eq Q]
    exact Q.solutions_product_of_split hk _ fun _ hc => P.split Q (Or.inr hc)

/-- In Theorem 19.4 each nonempty endpoint projects onto the common exterior. -/
theorem restrict_image_compl (hp : P.solutions.Nonempty) (hq : Q.solutions.Nonempty) :
    (P.region Q)ᶜ.restrict '' P.solutions = P.outside (P.region Q) ∧
    (P.region Q)ᶜ.restrict '' Q.solutions = P.outside (P.region Q) := by
  obtain ⟨h₁, h₂⟩ := P.solutions_product Q hl hk
  let f := fun x : (i : ι) → X i => ((P.region Q).restrict x, (P.region Q)ᶜ.restrict x)
  have h₁' := hp.image f
  have h₂' := hq.image f
  change f '' P.solutions = _ at h₁
  change f '' Q.solutions = _ at h₂
  rw [h₁, Set.prod_nonempty_iff] at h₁'
  rw [h₂, Set.prod_nonempty_iff] at h₂'
  have hp' := (congrArg (Set.image Prod.snd) h₁).trans (Set.snd_image_prod h₁'.1 _)
  have hq' := (congrArg (Set.image Prod.snd) h₂).trans (Set.snd_image_prod h₂'.1 _)
  rw [Set.image_image] at hp' hq'
  exact ⟨hp', hq'⟩

/-- Equation (19.3) of Theorem 19.4 for arbitrary coordinates outside the cone.
Both nonemptiness hypotheses allow projection away from the inside factors. -/
theorem restrict_image_eq (hp : P.solutions.Nonempty) (hq : Q.solutions.Nonempty)
    {W : Set ι} (hw : W ⊆ (P.region Q)ᶜ) :
    W.restrict '' P.solutions = W.restrict '' Q.solutions := by
  obtain ⟨h₁, h₂⟩ := P.restrict_image_compl Q hl hk hp hq
  have h := congrArg (Set.image (Set.restrict₂ (π := X) hw)) (h₁.trans h₂.symm)
  rw [Set.image_image, Set.image_image] at h
  exact h

end SHIGURE.Observation.Revision.Endpoint
