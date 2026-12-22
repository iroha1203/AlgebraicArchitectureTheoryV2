import Formal.SHIGURE.Part1.FixedModels
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueActions

/-! # Recovering value names from the specified reduct

## Implementation notes

The common names needed in Theorem 23.2 are the tagged entries of the
fixed data. Searching their finite list computes the inverse to the given
inclusion on its image. This avoids assuming an inverse, a decidable
predicate for membership in an image, or a choice of any change of model.
The construction works even if some of the fixed carriers are empty.
-/

universe u v w t

namespace SHIGURE.FiniteDetermination.Search.ValueNames

open CategoryTheory Observation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I} {K : Type t}
  (e : Enumeration K) (key : ∀ i, K → (L.input i).Tagged)
  (inj : ∀ i, Function.Injective (key i))
  (range : ∀ i, Set.range (key i) = {x | x.1 ∈ (L.input i).frame.fixed})

/-- Look up the original tagged value in a displayed carrier. -/
def lookup (i : I) (x : (L.input i).Tagged) : Option K :=
  letI := (L.input i).tagEq
  e.values.find? (fun k => decide (key i k = x))

include inj in
/-- The inverse search is exact on a finite image, even for a list with repetitions. -/
theorem lookup_iff (i : I) (x : (L.input i).Tagged) (k : K) :
    lookup e key i x = some k ↔ key i k = x := by
  letI := (L.input i).tagEq
  unfold lookup
  constructor
  · intro h
    have h' := List.find?_some h
    exact of_decide_eq_true h'
  · intro hk
    cases h : e.values.find? (fun l => decide (key i l = x)) with
    | none =>
      exact False.elim (List.find?_eq_none.mp h k (e.complete k) (decide_eq_true hk))
    | some l =>
      have h' := List.find?_some h
      have hl : key i l = x := of_decide_eq_true h'
      exact congrArg some (inj i (hl.trans hk.symm))

/-- Assemble all the prescribed names directly from the finite data and inclusions. -/
def ofShared [DecidableEq K] (inj : ∀ i, Function.Injective (key i))
    (range : ∀ i, Set.range (key i) = {x | x.1 ∈ (L.input i).frame.fixed}) :
    ValueNames L where
  Name := K
  equal := inferInstance
  name := lookup e key
  defined i x := by
    rw [Option.isSome_iff_exists]
    change (∃ k, lookup e key i x = some k) ↔ x ∈ {x | x.1 ∈ (L.input i).frame.fixed}
    rw [← range i]
    exact exists_congr fun k => lookup_iff e key inj i x k
  unique i x y k hx hy :=
    ((lookup_iff e key inj i x k).mp hx).symm.trans ((lookup_iff e key inj i y k).mp hy)

/-- Across arbitrary labels the test is the identity on the original common data. -/
theorem shared_iff [DecidableEq K] (i j : I)
    (f : (L.input i).Tagged → (L.input j).Tagged) :
    (ofShared e key inj range).Keeps i j f ↔ ∀ k, f (key i k) = key j k := by
  constructor
  · exact fun h k => ((lookup_iff e key inj j _ k).mp
      (h _ k ((lookup_iff e key inj i _ k).mpr rfl))).symm
  · intro h x k hx
    apply (lookup_iff e key inj j _ k).mpr
    rw [← (lookup_iff e key inj i x k).mp hx, h]

variable {σ : Signature.{u}} (n : ∀ i, Subsignature σ (L.theory i).signature)
  (M : Structure σ)
  (carriers : ∀ i s, M.carrier s = (L.input i).frame.carrier ((n i).val.onSort s))

/-- Embed the tagged values of the fixed structure using the specified carrier equalities. -/
def display (i : I) (x : Σ s, M.carrier s) : (L.input i).Tagged :=
  ⟨(n i).val.onSort x.1,cast (carriers i x.1) x.2⟩

/-- Closed inclusion and transport along equality cannot merge two tagged values. -/
theorem display_injective (i : I) : Function.Injective (display n M carriers i) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  have hst : s = t := (n i).property.1 (Sigma.mk.inj h).1
  subst t
  have he : cast (carriers i s) x = cast (carriers i s) y := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk s) ((Equiv.cast (carriers i s)).injective he)

/-- The fixed sorts of the inclusion give exactly the image of the displayed values. -/
theorem display_range
    (fixed : ∀ i, (L.input i).frame.fixed = Set.range (n i).val.onSort) (i : I) :
    Set.range (display n M carriers i) = {x | x.1 ∈ (L.input i).frame.fixed} := by
  rw [fixed]
  ext ⟨s,x⟩
  constructor
  · rintro ⟨⟨t,y⟩,h⟩
    exact ⟨t,congrArg Sigma.fst h⟩
  · rintro ⟨t,ht⟩
    change (n i).val.onSort t = s at ht
    subst s
    refine ⟨⟨t,cast (carriers i t).symm x⟩,?_⟩
    exact congrArg (Sigma.mk _) ((Equiv.cast (carriers i t)).apply_symm_apply x)

/-- No value names have to be guessed in the case of a common fixed reduct. -/
def ofReduct (values : Enumeration (Σ s, M.carrier s)) [DecidableEq (Σ s, M.carrier s)]
    (fixed : ∀ i, (L.input i).frame.fixed = Set.range (n i).val.onSort) :
    ValueNames L :=
  ofShared values (display n M carriers) (display_injective n M carriers)
    (display_range n M carriers fixed)

end SHIGURE.FiniteDetermination.Search.ValueNames
