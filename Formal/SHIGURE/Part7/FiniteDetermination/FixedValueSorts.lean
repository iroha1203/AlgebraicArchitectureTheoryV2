import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationDiagramTypes

/-! # Fixed sorts in the input groupoid and the two presentations

## Implementation notes

In Chapter 7 the given translations themselves preserve the observation
sorts. Check this at the type level, before enumerating even one model.
Checking only tagged elements cannot detect the exchange of two empty
carriers. A common sort name may have different displays in different
signatures. In the case of a fixed subsignature the displays are the
sort maps of its specified inclusions. A test on the generators suffices
even when there are infinitely many arrows in the quotient.
-/

universe u v w r s t z k l m

namespace SHIGURE.FiniteDetermination.Search.FixedSorts

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
  {A : Type m} (e : Enumeration A) (name : ∀ i, A → (L.theory i).signature.SortType)

/-- Verify the fixed sorts on the actual translation, independently of state values. -/
def test (i j : I) (τ : Interpretation (L.theory i) (L.theory j)) : Bool :=
  letI := (L.input j).sortEq
  e.values.all fun a => decide (τ.onSort (name i a) = name j a)

/-- The sort action is independent of the representative of the theory arrow. -/
theorem test_iff (i j : I) (τ : Interpretation (L.theory i) (L.theory j)) :
    test e name i j τ = true ↔
      ∀ a, Theory.sortMap (Theory.ofInterpretation τ) (name i a) = name j a := by
  letI := (L.input j).sortEq
  rw [test, all_iff, Theory.sortMap_ofInterpretation]
  exact forall_congr' fun _ => decide_eq_true_iff

/-- Check every comparison of the input groupoid, including the inverses. -/
def catalogue (J : Catalogue I) : Bool :=
  J.types.values.all fun i => J.types.values.all fun j =>
    (J.comparisons i j).values.all fun g => test e name i j (L.word g)

/-- The input check is exact on the supplied theory isomorphisms. -/
theorem catalogue_iff (J : Catalogue I) :
    catalogue e name J = true ↔
      ∀ i j (g : i ⟶ j) a, Theory.sortMap (L.theoryIso g).hom (name i a) = name j a := by
  rw [catalogue, all_iff]
  refine forall_congr' fun i => ?_
  rw [all_iff]
  refine forall_congr' fun j => ?_
  rw [all_iff]
  exact forall_congr' fun g => test_iff e name i j (L.word g)

/-- Every finite isomorphism used in an identification or comparison acts
correctly on the sorts, even when an entire component has no states. -/
theorem comparison (J : Catalogue I) (h : catalogue e name J = true)
    {x y : L.Node} (f : x ⟶ y) (a : A) :
    Theory.sortMap (Node.realize f).hom.base (name x.index a) = name y.index a := by
  rw [Node.realize_base]
  exact (catalogue_iff e name J).mp h _ _ f.1 a

variable {P : Type r} [Groupoid.{s} P]

/-- Test the translations of all given change types, including noninvertible ones. -/
def changes (C : Catalogue P) (S : Steps L P) : Bool :=
  C.types.values.all fun p => test e name _ _ (S.word p)

/-- At type level no state solutions are needed to test these words. -/
theorem changes_iff (C : Catalogue P) (S : Steps L P) :
    changes e name C S = true ↔ ∀ p a,
      (S.word p).onSort (name (S.src.obj p) a) = name (S.tgt.obj p) a := by
  rw [changes, all_iff]
  exact forall_congr' fun _ => test_iff e name _ _ _

/-- The semantic change reconstructed from an accepted record has the required sort map. -/
theorem change (C : Catalogue P) {S : Steps L P} (h : changes e name C S = true)
    (x : S.Solution) (a : A) :
    Theory.sortMap x.hom.base (name x.source.index a) = name x.target.index a := by
  rw [x.hom_base]
  exact (changes_iff e name C S).mp h x.raw.tag a

variable {V : Type t} [Quiver.{z} V] {W : Type k} [Quiver.{l} W]
  {R : HomRel (Paths V)} {K : HomRel (Paths W)} {ι : Shape K ⥤ Shape R}
  {D : Diagram L P V}

/-- Sort equalities propagate through the relations of the presentation. -/
theorem of_edges (X : Shape R ⥤ TotalModel.{u})
    (s : ∀ x, (X.obj x).base.signature.SortType)
    (h : ∀ f : Generators.Edge V,
      Theory.sortMap (X.map (edge R f.2.2)).base (s (vertex R f.1)) = s (vertex R f.2.1))
    {a b : Shape R} (g : a ⟶ b) :
    Theory.sortMap (X.map g).base (s a) = s b := by
  induction g using CategoryTheory.Quotient.induction with
  | h p =>
    induction p using Paths.induction with
    | id =>
      rw [(CategoryTheory.Quotient.functor R).map_id, X.map_id]
      rfl
    | comp p f ih =>
      rw [Functor.map_comp, Functor.map_comp]
      have hc {M N O : TotalModel.{u}} (u : M ⟶ N) (v : N ⟶ O) :
          Theory.sortMap (u ≫ v).base = Theory.sortMap v.base ∘ Theory.sortMap u.base :=
        Theory.sortMap_comp u.base v.base
      rw [hc, Function.comp_apply, ih]
      exact h ⟨_,_,f⟩

/-- Test all generator translations for every type and for the fixed input. -/
def diagrams (C : Catalogue P) (G : Generators V) (F : D.Fixed ι) : Bool :=
  (C.types.values.all fun p => G.edges.values.all fun f => test e name _ _ (D.word p f)) &&
    F.graph.edges.values.all fun f => test e name _ _ (F.values.word f)

/-- Precisely the sort equations of the two finite presentations. -/
theorem diagrams_iff (C : Catalogue P) (G : Generators V) (F : D.Fixed ι) :
    diagrams e name C G F = true ↔
      (∀ p (f : Generators.Edge V) a, (D.word p f).onSort
        (name ((D.index f.1).obj p) a) = name ((D.index f.2.1).obj p) a) ∧
      ∀ (f : Generators.Edge W) a, (F.values.word f).onSort (name (F.values.node f.1).index a) =
        name (F.values.node f.2.1).index a := by
  rw [diagrams, Bool.and_eq_true, all_iff, all_iff]
  refine and_congr (forall_congr' fun p => ?_) (forall_congr' fun _ => test_iff e name _ _ _)
  rw [all_iff]
  exact forall_congr' fun _ => test_iff e name _ _ _

/-- On any successful ambient diagram the property holds on all arrows. -/
theorem ambient (C : Catalogue P) (G : Generators V) {F : D.Fixed ι}
    (h : diagrams e name C G F = true) (X : D.Solution R)
    (a : A) {i j : Shape R} (g : i ⟶ j) :
    Theory.sortMap (X.diagram.map g).base (name (X.node i.as).index a) =
      name (X.node j.as).index a := by
  refine of_edges X.diagram (fun k => name (X.node k.as).index a) (fun f => ?_) g
  rw [X.edge_base]
  exact ((diagrams_iff e name C G F).mp h).1 X.raw.tag f a

/-- The same assertion for all arrows of the independent fixed shape. -/
theorem specified (C : Catalogue P) (G : Generators V) {F : D.Fixed ι}
    (h : diagrams e name C G F = true)
    (a : A) {i j : Shape K} (g : i ⟶ j) :
    Theory.sortMap (F.diagram.map g).base (name (F.values.node i.as).index a) =
      name (F.values.node j.as).index a := by
  refine of_edges F.diagram (fun k => name (F.values.node k.as).index a) (fun f => ?_) g
  rw [F.edge_base]
  exact ((diagrams_iff e name C G F).mp h).2 f a

end SHIGURE.FiniteDetermination.Search.FixedSorts
