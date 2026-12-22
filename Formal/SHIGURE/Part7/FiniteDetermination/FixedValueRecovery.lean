import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueNames
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueMorphisms
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueReduct

/-! # Recovery over a prescribed structure (Theorem 23.2)

## Implementation notes

A fixed reduct table at one of the labels already enumerates every
tagged value of the shared data. At any label the arrows of the finite
algorithm between accepted objects are exactly the arrows for that
fixed reduct. To see what the diagonal means for an observation we use
the action on terms, so this also covers a composite of partial operations
whenever the expression has a value.
-/

universe u v w t

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Reconstruction

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I} {σ : Signature.{u}}

namespace FixedReduct

variable (n : ∀ i, Subsignature σ (L.theory i).signature) (j : I)
  (r : FixedReduct (L.input j) (n j))
  (carriers : ∀ i s, r.model.carrier s = (L.input i).frame.carrier ((n i).val.onSort s))
  (fixedSorts : ∀ i, (L.input i).frame.fixed = Set.range (n i).val.onSort)

/-- Derive all the value tests from a fixed structure in the input. The
sort and value equalities and finite lists come from its own inventory. -/
def names (carriers : ∀ i s,
      r.model.carrier s = (L.input i).frame.carrier ((n i).val.onSort s))
    (fixedSorts : ∀ i, (L.input i).frame.fixed = Set.range (n i).val.onSort) :
    ValueNames L :=
  letI : DecidableEq (Σ s, r.model.carrier s) := r.input.tagEq
  ValueNames.ofReduct n r.model carriers r.input.tagged fixedSorts

/-- Exact identity at every one of the original entries, even across
distinct inclusions of the prescribed signature. -/
theorem names_iff (i k : I) (f : (L.input i).Tagged → (L.input k).Tagged) :
    (names n j r carriers fixedSorts).test i k f = true ↔
      ∀ x, f (ValueNames.display n r.model carriers i x) =
        ValueNames.display n r.model carriers k x := by
  letI : DecidableEq (Σ s, r.model.carrier s) := r.input.tagEq
  exact ((names n j r carriers fixedSorts).test_iff i k f).trans
    (ValueNames.shared_iff r.input.tagged (ValueNames.display n r.model carriers)
      (ValueNames.display_injective n r.model carriers)
      (ValueNames.display_range n r.model carriers fixedSorts) i k f)

end FixedReduct

namespace ValueNames

variable (d : ValueNames.{u,v,w,t} L) (i : I)
  {n : Subsignature σ (L.theory i).signature}
  (r : FixedReduct (L.input i) n) (x y : r.Accepted)

/-- Comparison entries between two results of the fixed-object algorithm. -/
abbrev Entry :=
  d.Maps i i (Interpretation.identity _) (r.lawful x) (r.lawful y)

/-- Enumerate the whole Hom on exactly the two selected fixed objects. -/
def entries : Enumeration (d.Entry i r x y) :=
  d.maps i i (Interpretation.identity _) (r.lawful x) (r.lawful y)

/-- Recover each fixed-model arrow, without forgetting the chosen endpoints. -/
noncomputable def recover (h : (L.input i).frame.fixed = Set.range n.val.onSort) :
    d.Entry i r x y ≃ (r.native x ⟶ r.native y) :=
  d.fixedHomEquiv i n r.model (r.lawful x) (r.lawful y) (r.fixed x) (r.fixed y) h

/-- Recover each arrow of the local fixed tables of Theorem 22.2. -/
noncomputable def recoverLocal (h : (L.input i).frame.fixed = Set.range n.val.onSort) :
    d.Entry i r x y ≃ (Fixed.read (r.native x) ⟶ Fixed.read (r.native y)) :=
  d.fixedLocalEquiv i n r.model (r.lawful x) (r.lawful y) (r.fixed x) (r.fixed y) h

/-- On the output of the computation the graph is the graph of the actual arrow. -/
theorem entries_complete (h : (L.input i).frame.fixed = Set.range n.val.onSort)
    (g : r.native x ⟶ r.native y) :
    ∃ f ∈ (d.entries i r x y).values, d.recover i r x y h f = g ∧
      ∀ s z, f.val.val s z = (FixedModel.Hom.modelHom g).hom.onSort s z := by
  obtain ⟨f,rfl⟩ := (d.recover i r x y h).surjective g
  exact ⟨f,(d.entries i r x y).complete _,rfl,
    fun s z => ((L.input i).identityMaps_apply _ _ f.val s z).symm⟩

/-- First project the equality of tagged entries onto the displayed carrier. -/
theorem entry_fixes (f : d.Entry i r x y)
    (s : (L.theory i).signature.SortType) (hs : s ∈ (L.input i).frame.fixed)
    (z : (L.input i).frame.carrier s) : f.val.val s z = z :=
  eq_of_heq (Sigma.mk.inj (d.fixes f.property ⟨s,z⟩ hs)).2

/-- Every observation term with prescribed output sort retains its literal
value, including nullary named values. No totality assumption on the term. -/
theorem observed_value (f : d.Entry i r x y)
    {Γ : List (L.theory i).signature.SortType} {s : (L.theory i).signature.SortType}
    (hs : s ∈ (L.input i).frame.fixed) (p : Term (L.theory i).signature Γ s)
    (a : Assignment (L.input i).frame.carrier Γ) (z : (L.input i).frame.carrier s)
    (hz : p.Evaluates x.val.model a z) :
    p.Evaluates y.val.model (a.map f.val.val) z := by
  let g := (L.input i).identityMaps (r.lawful x) (r.lawful y) f.val
  have eq : g.hom.onSort = f.val.val := funext fun k => funext fun v =>
    (L.input i).identityMaps_apply _ _ f.val k v
  have obs := g.hom.evaluates_map p a z hz
  rw [eq, d.entry_fixes i r x y f s hs z] at obs
  exact obs

end ValueNames

end SHIGURE.FiniteDetermination.Search
