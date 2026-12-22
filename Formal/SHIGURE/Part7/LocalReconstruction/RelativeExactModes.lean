import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Mathlib.CategoryTheory.CodiscreteCategory

/-! # Exact admissibility and comparison tests for the coefficient modes

## Implementation notes

In Equation (22.5) a rejected candidate need not have any acceptable
comparisons, even to itself. Testing an arbitrary morphism between raw
records therefore uses the equality of functors on the named side of
the round trip. The proof is independent of closure under isomorphisms.
Only after those tests does the construction form the two pullbacks of
Construction 8.8. This keeps noninvertible changes, chosen witnesses,
the fixed identification and the evaluation in the very same set.
-/

noncomputable section

universe u v w z r s i j m n p q k

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges SemanticChanges

/-- A primitive row whose reading and assembly restore the given names and every map.
The table side can have a larger universe and additional presentations. -/
abbrev ExactRow (X : Type u) [Category.{v} X] :=
  {N : Row.{u,v,w,z} X // N.reading.functor ⋙ N.reading.inverse = 𝟭 X}

namespace ExactRow

variable {X : Type u} [Category.{v} X]

/-- Every actual category isomorphism gives a row with this property. -/
def ofIso {Y : Type u} [Category.{v} Y] (e : Cat.of X ≅ Cat.of Y) : ExactRow X :=
  ⟨Row.ofIso e, Row.ofIso_recovery e⟩

/-- The identity retains both names, but the constant equivalence of this
two-object category fails exact recovery at the second name. -/
theorem exact_test :
    let C := Codiscrete Bool
    let F : C ⥤ C := (Functor.const C).obj ⟨false⟩
    let E := CategoryTheory.Equivalence.mk F F Codiscrete.natIso Codiscrete.natIso
    (∃ N : ExactRow.{0,0,0,0} C, N.val = Row.ofEquivalence CategoryTheory.Equivalence.refl) ∧
      ¬ ∃ N : ExactRow.{0,0,0,0} C, N.val = Row.ofEquivalence E := by
  intro C F E
  refine ⟨⟨⟨Row.ofEquivalence CategoryTheory.Equivalence.refl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨N, h⟩
  have m := N.property
  rw [h] at m
  exact Bool.false_ne_true (congrArg (fun L : C ⥤ C => (L.obj ⟨true⟩).as) m)

variable (N : ExactRow.{u,v,w,z} X)

/-- The core remembers both components of all isomorphisms. -/
def core : ExactRow (ModelGroupoid X) :=
  ⟨N.val.core, N.val.core_recovery N.property⟩

/-- Here a change is an arbitrary morphism, before restricting comparisons to isomorphisms. -/
def changes : ExactRow (ChangeGroupoid X) :=
  ⟨N.val.changes, N.val.changes_recovery N.property⟩

/-- The tests can depend jointly on the change and a separately named
parameter and witness record. Their comparisons are not required to be independent. -/
def witnessed {W : Type r} [Groupoid.{s} W] (B : ExactRow.{r,s,i,j} W) :
    ExactRow (ChangeGroupoid X × W) := by
  refine ⟨Row.ofEquivalence (N.val.changes.reading.prod B.val.reading), ?_⟩
  change (N.val.changes.reading.functor ⋙ N.val.changes.reading.inverse).prod
    (B.val.reading.functor ⋙ B.val.reading.inverse) = _
  rw [N.val.changes_recovery N.property, B.property]
  rfl

section Tests

variable [IsGroupoid X] (Q : Criteria X)

/-- Test the independently assembled primitive records and comparison graphs. -/
abbrev localTests := Q.read (N.val.exactReading N.property)

/-- Equation (22.5) on all raw objects and arrows, including arrows where
one or both endpoints fail the object test. -/
theorem tests (x y : X) (f : x ⟶ y) :
    (Q.objects.value x ↔ (N.localTests Q).objects.value (N.val.reading.functor.obj x)) ∧
    ((Q.arrows x y).value f ↔
      ((N.localTests Q).arrows _ _).value (N.val.reading.functor.map f)) := by
  refine ⟨N.val.exact_iff Q N.property x, ?_⟩
  let check (P : X ⥤ X) := (Q.arrows (P.obj x) (P.obj y)).value (P.map f)
  change check (𝟭 X) ↔ check (N.val.reading.functor ⋙ N.val.reading.inverse)
  rw [N.property]

/-- On records the original named assembly is a quasi-inverse. Its full
faithfulness lifts the unit without introducing a choice of representative. -/
private def back :
    Q.assembly (N.val.exactReading N.property) ⋙
      Q.reading _ (Row.exact_renaming Q N.val N.property) ≅ 𝟭 _ :=
  let E := N.val.exactReading N.property
  let K := Q.fullyFaithful E
  let d := (Q.unit E (Row.exact_renaming Q N.val N.property)).symm
  NatIso.ofComponents (fun x => K.preimageIso (d.app ((Q.assembly E).obj x))) (by
    intro x y f
    apply K.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.preimageIso_hom, K.map_preimage, K.map_preimage]
    exact d.hom.naturality ((Q.assembly E).map f))

/-- All admissible records with exactly the arrows specified by the comparison test.
Use the prescribed assembly and retain the actual unit on the native side. -/
def records : Q.Record ≌ (N.localTests Q).Record :=
  (CategoryTheory.Equivalence.mk (Q.assembly _) (Q.reading _
    (Row.exact_renaming Q N.val N.property)) (N.back Q).symm
    (Q.unit _ (Row.exact_renaming Q N.val N.property)).symm).symm

/-- For each accepted pair the local raw comparison has a unique admissible
preimage, including its witness and parameter components. -/
theorem unique_record {x y : Q.Record}
    (f : (N.records Q).functor.obj x ⟶ (N.records Q).functor.obj y) :
    ∃! g : x ⟶ y, N.val.reading.functor.map g.val = f.val := by
  let K := (N.records Q).fullyFaithfulFunctor
  refine ⟨K.preimage f, congrArg Subtype.val (K.map_preimage f), ?_⟩
  intro g h
  exact K.map_injective ((Subtype.ext h).trans (K.map_preimage f).symm)

end Tests

section Fixed

variable [IsGroupoid X] (Q : Criteria X)
    {M : Type m} [Category.{n} M] (L : Row.{m,n,p,q} M) (F : Q.Record ⥤ M) (a : M)

/-- The identification on a marked input recovers the actual maps in both
directions, even when the candidate and the realization use different readings. -/
theorem unique_mark (x : Marked.Local (N.records Q) L.reading F a) :
    ∃! i : F.obj ((N.records Q).inverse.obj x.fst) ≅ a,
      L.reading.functor.map i.hom = x.iso.hom ∧ L.reading.functor.map i.inv = x.iso.inv := by
  refine ⟨(Marked.assembleObj (N.records Q) L.reading F a x).iso,
    Marked.assemble_mark (N.records Q) L.reading F a x, ?_⟩
  intro i hi
  apply Iso.ext
  exact L.reading.functor.map_injective
    (hi.1.trans (Marked.assemble_mark (N.records Q) L.reading F a x).1.symm)

variable {E : Type k} (A : EndpointFiber F a ⥤ Discrete E) (V : Set E)

/-- The test for each local mark is taken from the original evaluation
graph, before restricting its values. -/
abbrev values := EvaluationTables.read (Marked.assembly (N.records Q) L.reading F a) A V

/-- Both evaluation and membership are read at the actual mark. No
membership hypothesis on the value is needed for either conclusion. -/
theorem value_iff (x : EndpointFiber F a) :
    let y := (Marked.reading (N.records Q) L.reading F a).obj x
    let t := N.values Q L F a A V
    (t.evaluation.obj y).as = (A.obj x).as ∧
      ((t.evaluation.obj y).as ∈ t.allowed ↔ (A.obj x).as ∈ V) :=
  ⟨EvaluationTables.value_read _ _ (Marked.restore (N.records Q) L.reading F a) A V x,
    EvaluationTables.allowed_iff _ _ (Marked.restore (N.records Q) L.reading F a) A V x⟩

/-- Equation (22.4) for the tested records with the fixed identification and allowed value. -/
def solutions :
    ConditionalFiber F a A V ≌
      Evaluated.Local (Marked.assembly (N.records Q) L.reading F a) A V :=
  (Evaluated.equivalence _ _ (Marked.restore (N.records Q) L.reading F a) A V
    (Marked.recover (N.records Q) L.reading F a)).symm

/-- The local comparison recovers a unique semantic comparison. Its raw
record component alone determines the lift because both other coordinates are fixed. -/
theorem unique_solution {x y : ConditionalFiber F a A V}
    (g : (N.solutions Q L F a A V).functor.obj x ⟶ (N.solutions Q L F a A V).functor.obj y) :
    ∃! f : x ⟶ y, N.val.reading.functor.map f.fst.fst.val = g.fst.fst.val := by
  let K := (N.solutions Q L F a A V).fullyFaithfulFunctor
  refine ⟨K.preimage g, ?_, ?_⟩
  · exact congrArg (fun h => h.fst.fst.val) (K.map_preimage g)
  · intro f hf
    apply K.map_injective
    rw [K.map_preimage]
    exact Limits.CategoricalPullback.hom_ext
      (Limits.CategoricalPullback.hom_ext (Subtype.ext hf) (Subsingleton.elim _ _))
      (Subsingleton.elim _ _)

end Fixed

end ExactRow

end SHIGURE.Reconstruction.Relative
