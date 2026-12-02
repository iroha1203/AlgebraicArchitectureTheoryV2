import Formal.SHIGURE.Part3.SemanticChanges.AmbientPartialGraphs
import Mathlib.CategoryTheory.Sites.Sieves

/-!
# Values of selected computations on generalized inputs

For the original program evaluations in Construction 7.5, a computation
specifies a functional graph on all generalized inputs, stable under
restriction. Its defined inputs form a sieve. Presenting just that sieve
by a mono recovers the actual value arrow from the universal input.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.ProgramTerm

variable {D : Type*} [Category* D] {X Y V Z : D}

/-- The graph of a partially defined natural operation on generalized inputs. -/
structure StageValue (X Y : D) where
  /-- The computation at an input with the indicated domain stage. -/
  holds {Z : D} (x : Z ⟶ X) (y : Z ⟶ Y) : Prop
  /-- Restricting a defined computation restricts its input and its value. -/
  restrict {Z U : D} {x : Z ⟶ X} {y : Z ⟶ Y} (h : holds x y) (k : U ⟶ Z) :
    holds (k ≫ x) (k ≫ y)
  /-- The computation determines its output on a given generalized input. -/
  functional {Z : D} {x : Z ⟶ X} {y y' : Z ⟶ Y} : holds x y → holds x y' → y = y'

namespace StageValue

/-- The generalized inputs where the computation has an output. -/
def domain (p : StageValue X Y) : Sieve X where
  arrows _ x := ∃ y, p.holds x y
  downward_closed h k := by
    obtain ⟨y, hy⟩ := h
    exact ⟨k ≫ y, p.restrict hy k⟩

/-- A universal input for this domain sieve. No output arrow is part of the data. -/
structure DomainPresentation (s : Sieve X) where
  /-- The mono of the chosen representative of the domain. -/
  mono : MonoOver X
  /-- This generalized input is defined. -/
  generic : s mono.arrow
  /-- Every defined input factors through the generic one. -/
  factor {Z : D} (x : Z ⟶ X) (hx : s x) : ∃ k : Z ⟶ (mono : D), k ≫ mono.arrow = x

/-- Recover the arrow on the displayed domain by evaluating its generic input. -/
noncomputable def asPartial (p : StageValue X Y) (c : DomainPresentation p.domain) :
    AmbientPartial X Y :=
  ⟨c.mono, Classical.choose c.generic⟩

/-- The computed generic value represents exactly the original graph at every stage. -/
theorem asPartial_graph_iff (p : StageValue X Y) (c : DomainPresentation p.domain)
    (x : Z ⟶ X) (y : Z ⟶ Y) :
    p.holds x y ↔ StageGraph (p.asPartial c).dom (p.asPartial c).val x y := by
  have hval : p.holds c.mono.arrow (p.asPartial c).val := Classical.choose_spec c.generic
  constructor
  · intro h
    obtain ⟨k, hk⟩ := c.factor x ⟨y, h⟩
    refine ⟨k, hk, p.functional ?_ h⟩
    rw [← hk]
    exact p.restrict hval k
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    exact p.restrict hval k

/-- A displayed partial arrow defines a computation on arbitrary stages. -/
def ofAmbient (p : AmbientPartial X Y) : StageValue X Y where
  holds := StageGraph p.dom p.val
  restrict h k := by
    obtain ⟨i, rfl, rfl⟩ := h
    exact ⟨k ≫ i, Category.assoc _ _ _, Category.assoc _ _ _⟩
  functional := p.stageGraph_functional

/-- Its original domain is a universal input for the resulting sieve. -/
def ofAmbientDomain (p : AmbientPartial X Y) : DomainPresentation (ofAmbient p).domain where
  mono := p.dom
  generic := ⟨p.val, p.stageGraph_self⟩
  factor _ h := by
    obtain ⟨_, k, hk, _⟩ := h
    exact ⟨k, hk⟩

/-- A total arrow evaluates by composition on every generalized input. -/
def ofTotal (f : X ⟶ Y) : StageValue X Y where
  holds x y := x ≫ f = y
  restrict h k := by rw [Category.assoc, h]
  functional h h' := h.symm.trans h'

/-- Read the global value from definedness on the identity input. -/
noncomputable def totalValue (p : StageValue X Y) (h : p.domain (𝟙 X)) : X ⟶ Y :=
  Classical.choose h

/-- A computation defined at the identity is represented by that value on every stage. -/
theorem totalValue_graph_iff (p : StageValue X Y) (h : p.domain (𝟙 X))
    (x : Z ⟶ X) (y : Z ⟶ Y) : p.holds x y ↔ x ≫ p.totalValue h = y := by
  have hv : p.holds (𝟙 X) (p.totalValue h) := Classical.choose_spec h
  have hx : p.holds x (x ≫ p.totalValue h) := by
    simpa only [Category.comp_id] using p.restrict hv x
  exact ⟨fun hy => p.functional hx hy, fun he => he ▸ hx⟩

/-- Sequence two computations on their actual intermediate value and domain. -/
def comp (p : StageValue X Y) (q : StageValue Y V) : StageValue X V where
  holds x z := ∃ y, p.holds x y ∧ q.holds y z
  restrict h k := by
    obtain ⟨y, hy, hz⟩ := h
    exact ⟨k ≫ y, p.restrict hy k, q.restrict hz k⟩
  functional h h' := by
    obtain ⟨y, hy, hz⟩ := h
    obtain ⟨y', hy', hz'⟩ := h'
    obtain rfl := p.functional hy hy'
    exact q.functional hz hz'

/-- A pullback of the two participating legs presents the sequential computation. -/
theorem comp_ofAmbient_graph_iff (p : AmbientPartial X Y) (q : AmbientPartial Y V)
    [Limits.HasPullback p.val q.dom.arrow] (x : Z ⟶ X) (z : Z ⟶ V) :
    ((ofAmbient p).comp (ofAmbient q)).holds x z ↔ StageGraph (p.comp q).dom (p.comp q).val x z :=
  (p.stageGraph_comp_iff q x z).symm

end StageValue

end SHIGURE.SemanticChanges.ProgramTerm
