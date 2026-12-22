import Formal.SHIGURE.Part7.ChangePathsCosts.TimedRelativeSquares
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathIsomorphism
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedTreeDecompositionPaths

/-! # Reading the timed search on the two sides of reconstruction (Theorem E.6)

## Implementation notes

The state functor is the original total comparison of Theorem 22.2.
Each witnessed rule is read over the local arrow groupoid of Theorem
22.5 using the same type and witness choices as the finite computation
of Theorem 23.2. The clock and the external fixed positions are unchanged.
In particular coincident positions can still have different identifications.
The last result compares the *computed* tree rows with the objective on
the iterated two-fiber product of the relative tables.
-/

noncomputable section

universe u v w p ph b bh j q d r

namespace SHIGURE.TimedPaths.Native.Local

open CategoryTheory ConstrainedChanges SemanticChanges Observation TreeOptimization
  FiniteDetermination.Search FiniteDetermination.Search.Labeling Reconstruction.Translated

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
    {P : Type p} [Groupoid.{ph} P] {B : Type b} [Groupoid.{bh} B]
    (S : Steps L P) (D : Restrictions S.Solution B)
    {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (fixed : J → L.Node)

/-- The reconstructed path groupoid, with the fixed models read on their own carriers. -/
abbrev Paths :=
  GeneralFixedPath (rules S D) n pos
    (fun k => Reconstruction.Translated.reading.obj (fixed k).obj)

/-- The actual fixed path functor of §8.4 with the two concrete readings. -/
def paths : (Native.reading S D).Paths pos fixed ⥤ Paths S D pos fixed :=
  generalFixedPathMap (Native.reading S D).steps (rules S D) Reconstruction.Translated.reading
    (records S D) (cell S D) n pos (fun k => (fixed k).obj)
    (fun k => Reconstruction.Translated.reading.obj (fixed k).obj) (fun _ => Iso.refl _)

/-- No choices remain in the inverse on the specified names. -/
def objects : (Native.reading S D).Paths pos fixed ≃ Paths S D pos fixed :=
  Equiv.ofBijective (paths S D pos fixed).obj
    (Transport.obj_bijective (Native.reading S D).steps (rules S D)
      Reconstruction.Translated.reading (records S D) (cell S D) pos (fun k => (fixed k).obj)
      (fun k => Reconstruction.Translated.reading.obj (fixed k).obj) (fun _ => Iso.refl _)
      (Cat.equivOfIso totalIso).fullyFaithfulFunctor
      (Cat.objects.mapIso totalIso).toEquiv.bijective
      (Cat.objects.mapIso (recordIso S D)).toEquiv.bijective)

/-- The actual graph reading preserves and reflects all the incidence squares. -/
def fullyFaithful : (paths S D pos fixed).FullyFaithful :=
  Transport.fullyFaithful (Native.reading S D).steps (rules S D)
    Reconstruction.Translated.reading (records S D) (cell S D) pos (fun k => (fixed k).obj)
    (fun k => Reconstruction.Translated.reading.obj (fixed k).obj) (fun _ => Iso.refl _)
    (Cat.equivOfIso totalIso).fullyFaithfulFunctor
    (Cat.equivOfIso (recordIso S D)).fullyFaithfulFunctor

/-- All named fixed identifications survive, including both endpoints at length zero. -/
theorem marks (x : (Native.reading S D).Paths pos fixed) (k : J) :
    generalFixedIdentification (objects S D pos fixed x) k =
      Reconstruction.Translated.reading.mapIso (generalFixedIdentification x k) :=
  (generalFixedPathMap_identification (Native.reading S D).steps (rules S D)
    Reconstruction.Translated.reading (records S D) (cell S D) n pos (fun j => (fixed j).obj)
    (fun j => Reconstruction.Translated.reading.obj (fixed j).obj) (fun _ => Iso.refl _)
    x k).trans (Iso.trans_refl _)

/-- The time-indexed record keeps its tag, both endpoint models, and its actual witness. -/
theorem step_at (x : (Native.reading S D).Paths pos fixed) (i : Fin n) :
    ((objects S D pos fixed x).fst.edge i).data = (x.fst.edge i).data ∧
    ((rules S D).obj ((objects S D pos fixed x).fst.edge i)).of.hom =
      Reconstruction.Translated.reading.map ((x.fst.edge i).data.1.hom) :=
  ⟨rfl, rfl⟩

/-- The joint comparison name, the local square and the witness stay at that same time. -/
theorem comparison_at {x y : (Native.reading S D).Paths pos fixed} (f : x ⟶ y) (i : Fin n) :
    let a := ((paths S D pos fixed).map f).fst.edge i
    a.val.1.val.1 = (f.fst.edge i).val.1.val.1 ∧
    (rules S D).map a = (compared S D _ _ (f.fst.edge i)).val.1.2.val ∧
    a.val.2 = D.witnesses.map (f.fst.edge i) :=
  ⟨rfl, rfl, rfl⟩

variable {Q : Type q} [Fintype Q] (c : Q → D.Record → ℚ≥0)

/-- The price on the local records is computed by the original indexed fees. -/
def fee (z : Paths S D pos fixed) : ℚ≥0 :=
  ∑ i, ∑ a, c a ((restore S D).obj (z.fst.edge i))

/-- Reading the actual tuple keeps the original fee at every length. -/
theorem fee_read (x : (Native.reading S D).Paths pos fixed) :
    fee S D pos fixed c (objects S D pos fixed x) =
      (Native.reading S D).cost pos fixed c x := rfl

variable (K : Catalogue I) (M : Catalogue P) (N : Catalogue B)
    (pins : Enumeration J)

/-- For the catalogue whose comparisons are actual pairs of theory isomorphisms,
the finite equality check distinguishes exactly the local square and the witness
correspondence. An extra name alone cannot give a new arrow. -/
theorem step_equal_iff
    (typed : ∀ p q, Function.Injective (fun f : p ⟶ q =>
      ((L.theoryIso (S.src.map f)).hom, (L.theoryIso (S.tgt.map f)).hom)))
    {x y : D.Record} (f g : x ⟶ y) :
    equalRules S D K M N f g = true ↔
      (rules S D).map ((records S D).map f) = (rules S D).map ((records S D).map g) ∧
        D.witnesses.map f = D.witnesses.map g := by
  rw [equalRules_iff_native S D K M N typed]
  exact and_congr
    ⟨congrArg Reconstruction.Relative.Changes.native.functor.map,
      Reconstruction.Relative.Changes.native.fullyFaithfulFunctor.map_injective⟩ Iff.rfl

/-- Primitive equality of two accepted rows is exactly equality of the reconstructed
fixed-path maps in the local category. -/
theorem comparison_equal_iff (t : TheoryEquality L)
    (x y : Native.Tables S D pos fixed) (a b : Parts x y)
    (ha : a ∈ arrows S D K M N t pos fixed pins x y)
    (hb : b ∈ arrows S D K M N t pos fixed pins x y) :
    sameParts x y (same t) (equalRules S D K M N) a b = true ↔
      (paths S D pos fixed).map (realize S D K M N t pos fixed pins x y a ha) =
        (paths S D pos fixed).map (realize S D K M N t pos fixed pins x y b hb) := by
  rw [Native.separation S D K M N t pos fixed pins x y a b ha hb]
  exact ⟨congrArg (paths S D pos fixed).map, (fullyFaithful S D pos fixed).map_injective⟩

/-- Every local comparison of the decoded endpoints comes from the computed zero-cost rows. -/
theorem comparisons (h₀ : ∃ k, pos k = 0) (t : TheoryEquality L)
    (x y : Native.Tables S D pos fixed)
    (f : objects S D pos fixed ((Native.reading S D).path x) ⟶
      objects S D pos fixed ((Native.reading S D).path y)) :
    ∃ a, ∃ h : a ∈ arrows S D K M N t pos fixed pins x y,
      (paths S D pos fixed).map (realize S D K M N t pos fixed pins x y a h) = f := by
  let e := fullyFaithful S D pos fixed
  obtain ⟨a, h, ha⟩ := (Native.reading S D).comparisons_complete x y pins
    (same t) (same_iff t) h₀ (Node.arrows K) (ruleArrows S D K M N) (e.preimage f)
  exact ⟨a, h, (congrArg (paths S D pos fixed).map ha).trans (e.map_preimage f)⟩

variable [Fintype J] [DecidableEq J] {U : Type d} [Fintype U]
    (F : U → TreeOptimization.Term (Variables S D K M N fixed (n := n)))
    {V : Type r} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (root : V) (bags : V → Finset (Slot n J))
    (hr : ∀ k, (G.induce {t | k ∈ bags t}).Connected)
    (site : Alphabet.Factor n J U Q → V)
    (hs : ∀ d, ((alphabet S D K M N).terms (src S D) (tgt S D) fixed pos F c d).support ⊆
      bags (site d))
    (legal : (Native.reading S D).Paths pos fixed → Prop)
    (s : Scan (fun x : Native.Tables S D pos fixed => legal ((Native.reading S D).path x)))
    (ok : ∀ z x, decode S D K M N pos fixed z = some x →
      ((∀ d, (F d).test (onSet z (F d).support) = true) ↔ legal ((Native.reading S D).path x)))

include pins s ok in
/-- The original tree recovers exactly the local objects with admitted names at the
minimal price. The test on a local object is applied to its actual assembled tuple. -/
theorem solveTree_read (y : Paths S D pos fixed) :
    let out := solveTree S D K M N pos fixed F c hG root bags hr site hs
    (∃ u ∈ out.2, ∃ x, decode S D K M N pos fixed u = some x ∧
      objects S D pos fixed ((Native.reading S D).path x) = y) ↔
      (Native.reading S D).family pos fixed
        (fun a b f => ∃ g : a.index ⟶ b.index, f.iso.hom.base = (L.theoryIso g).hom)
        legal ((objects S D pos fixed).symm y) ∧ (fee S D pos fixed c y : Value) = out.1 := by
  obtain ⟨z, rfl⟩ := (objects S D pos fixed).surjective y
  simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply, fee_read]
  exact (solveTree_spec S D K M N pos fixed F c hG root bags hr site hs pins legal s ok).2 z

end SHIGURE.TimedPaths.Native.Local
