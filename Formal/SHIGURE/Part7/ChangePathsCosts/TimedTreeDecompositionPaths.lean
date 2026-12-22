import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathCandidates
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathTerms

/-! # Theorem E.6 on the finite-carrier inputs of Theorem 23.2

## Implementation notes

The tree solver operates on individual timed variables from the primitive
inventories. The hypotheses on the extra local relations compare them with the
original stopping tests on a single well-typed assignment. `Alphabet.globalTest`
and `Alphabet.globalTest_iff` give such a relation for any stopping test.
The global traversal is used to prove correctness. It is absent from `solveTree`.

The decoded witnesses inhabit the actual repeated pullback. Their comparison
tables are computed by the zero-cost search, with the original witness
correspondences. Identities, inverses and compositions use `Reading.identities_retained`,
`Reading.reverse_retained` and `Reading.compose_retained`.
-/

namespace SHIGURE.TimedPaths.Native

open CategoryTheory SHIGURE.Observation SHIGURE.TreeOptimization
  SHIGURE.FiniteDetermination.Search SHIGURE.FiniteDetermination.Search.Labeling

universe u v w p ph b bh j q d r

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
    {P : Type p} [Groupoid.{ph} P] {B : Type b} [Groupoid.{bh} B]
    (S : Steps L P) (D : Restrictions S.Solution B)
    (K : Catalogue I) (M : Catalogue P) (N : Catalogue B)

/-- Form the independent variable domains from the original type and carrier input. -/
def alphabet : Alphabet L.Node D.Record :=
  ⟨Node.enumerate L K, rules S D M N, Node.arrows K⟩

variable {J : Type j} [Fintype J] [DecidableEq J] {n : ℕ}
    (pos : J → Fin (n + 1)) (fixed : J → L.Node)

/-- The independent slots at the specified times, with their own change-type indices. -/
abbrev Variables :=
  (alphabet S D K M N).Domain (src S D) (tgt S D) fixed (n := n)

/-- Check the tags and recover an actual tuple of witnessed primitive changes. -/
def decode (z : ∀ k, Variables S D K M N fixed (n := n) k) :
    Option (Tables S D pos fixed) :=
  (alphabet S D K M N).decode (src S D) (tgt S D) fixed pos z

variable {Q : Type q} [Fintype Q] {U : Type d} [Fintype U]
    (F : U → TreeOptimization.Term (Variables S D K M N fixed (n := n)))
    (c : Q → D.Record → ℚ≥0)
    {V : Type r} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (root : V) (bags : V → Finset (Slot n J))
    (hr : ∀ k, (G.induce {t | k ∈ bags t}).Connected)
    (site : Alphabet.Factor n J U Q → V)
    (hs : ∀ d, ((alphabet S D K M N).terms (src S D) (tgt S D) fixed pos F c d).support ⊆
      bags (site d))

/-- Run the min-plus recurrence on the given tree. This function uses no prior
enumeration of legal or optimal paths. -/
def solveTree : Value × Finset (∀ k, Variables S D K M N fixed (n := n) k) :=
  TreeOptimization.optimize
    ((alphabet S D K M N).terms (src S D) (tgt S D) fixed pos F c)
    hG root bags hr site hs

variable (pins : Enumeration J) (legal : (reading S D).Paths pos fixed → Prop)
    (s : Scan (fun x : Tables S D pos fixed => legal ((reading S D).path x)))
    (ok : ∀ z x, decode S D K M N pos fixed z = some x →
      ((∀ d, (F d).test (onSet z (F d).support) = true) ↔ legal ((reading S D).path x)))

include pins s ok

/-- Theorem E.6. The tree returns infinity exactly for an empty named family.
Every finite minimum is read back at exactly its achieving objects. -/
theorem solveTree_spec :
    let out := solveTree S D K M N pos fixed F c hG root bags hr site hs
    let family := (reading S D).family pos fixed
      (fun x y f => ∃ g : x.index ⟶ y.index, f.iso.hom.base = (L.theoryIso g).hom) legal
    (out.1 = ⊤ ↔ ¬ ∃ z, family z) ∧
    ∀ z, (∃ u ∈ out.2, ∃ x, decode S D K M N pos fixed u = some x ∧ (reading S D).path x = z) ↔
      family z ∧ ((reading S D).cost pos fixed c z : Value) = out.1 := by
  have hv : (solveTree S D K M N pos fixed F c hG root bags hr site hs).1 =
      (optimize S D K M N pos fixed pins c s).1 :=
    (alphabet S D K M N).local_value (src S D) (tgt S D) fixed pos F c s ok
      hG root bags hr site hs pins
  have hm := (alphabet S D K M N).local_objects (src S D) (tgt S D) fixed pos F c s ok
    hG root bags hr site hs pins
  dsimp only
  rw [hv]
  refine ⟨empty_iff S D K M N pos fixed pins c legal s, ?_⟩
  intro z
  rw [← objects_iff S D K M N pos fixed pins c legal s z, List.mem_map]
  constructor
  · rintro ⟨u, hu, x, hx, he⟩
    exact ⟨x, (hm x).mp ⟨u, hu, hx⟩, he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨u, hu, hd⟩ := (hm x).mpr hx
    exact ⟨u, hu, x, hd, he⟩

/-- For every two optimal objects, recover names from the computed tree and every
actual comparison from their zero-cost primitive search. -/
theorem solveTree_full (h₀ : ∃ k, pos k = 0) (t : TheoryEquality L)
    (x y : (reading S D).Optimal pos fixed
      (fun u v f => ∃ g : u.index ⟶ v.index, f.iso.hom.base = (L.theoryIso g).hom) legal c) :
    let out := (solveTree S D K M N pos fixed F c hG root bags hr site hs).2
    ∃ i ∈ out, ∃ j ∈ out,
      ∃ u v, decode S D K M N pos fixed i = some u ∧ decode S D K M N pos fixed j = some v ∧
      ∃ hu : (reading S D).path u = x.obj, ∃ hv : (reading S D).path v = y.obj,
      ∀ f : x ⟶ y, ∃ a, ∃ ha : a ∈ arrows S D K M N t pos fixed pins u v,
        realize S D K M N t pos fixed pins u v a ha =
          eqToHom hu ≫ f.hom ≫ eqToHom hv.symm := by
  have hm := (alphabet S D K M N).local_objects (src S D) (tgt S D) fixed pos F c s ok
    hG root bags hr site hs pins
  obtain ⟨u, hu, v, hv, eu, ev, h⟩ :=
    recover_full S D K M N t pos fixed pins c legal s h₀ x y
  obtain ⟨i, hi, ei⟩ := (hm u).mpr hu
  obtain ⟨j, hj, ej⟩ := (hm v).mpr hv
  exact ⟨i, hi, j, hj, u, v, ei, ej, eu, ev, h⟩

/-- Comparison-invariant fees imply that the decoded winners of the supplied
tree are closed under isomorphism within the declared finite family. -/
theorem solveTree_closed (hc : ∀ q x y, (x ⟶ y) → c q x = c q y)
    {x y : (reading S D).Paths pos fixed}
    (hx : ∃ u ∈ (solveTree S D K M N pos fixed F c hG root bags hr site hs).2,
      ∃ p, decode S D K M N pos fixed u = some p ∧ (reading S D).path p = x)
    (hy : (reading S D).family pos fixed
      (fun a b f => ∃ g : a.index ⟶ b.index, f.iso.hom.base = (L.theoryIso g).hom) legal y)
    (f : x ≅ y) :
    ∃ u ∈ (solveTree S D K M N pos fixed F c hG root bags hr site hs).2,
      ∃ p, decode S D K M N pos fixed u = some p ∧ (reading S D).path p = y := by
  have h := (solveTree_spec S D K M N pos fixed F c hG root bags hr site hs pins legal s ok).2
  refine (h y).mpr ⟨hy, ?_⟩
  rw [← (reading S D).cost_eq pos fixed c hc f.hom]
  exact ((h x).mp hx).2

end SHIGURE.TimedPaths.Native
