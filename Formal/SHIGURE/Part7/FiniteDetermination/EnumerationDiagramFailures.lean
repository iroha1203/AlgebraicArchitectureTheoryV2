import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationDiagramExamples

/-! # When the theory indices of Theorem 8.12 do not exist

## Implementation notes

Keep the two singleton sorts of Theorem 23.2 throughout. Equating a loop
with its stationary path distinguishes the two translations already in
the theory category. For the fixed identification, use two vertices
connected by a generator. On a single identity loop every permutation
would be natural. Two vertices let us vary just one component while
keeping both diagrams and all state maps unchanged.
-/

namespace SHIGURE.FiniteDetermination.Search.DiagramExamples.Types

open CategoryTheory Presentation Executions Examples SortSwap

/-- The transposition on the generator commutes with both permitted
comparisons of Theorem 23.2, before imposing the path relation. -/
def exchangeLoop : Diagram labels Name V where
  index _ := 𝟭 _
  word _ _ := perm true
  square {p q} f _ := by
    have h : f ≫ (true : q ⟶ q) = (true : p ⟶ p) ≫ f := by cases f <;> rfl
    exact (labels.word_comp f (true : q ⟶ q)).symm.trans
      ((congrArg (fun g : p ⟶ q => Theory.ofInterpretation (labels.word g)) h).trans
        (labels.word_comp (true : p ⟶ p) f))

/-- The generating relation in Theorem 23.2 would identify the two
distinct theory morphisms if a chart for the exchange existed. -/
theorem no_exchange_chart (p : Name) :
    ¬ ∃ X : Shape R ⥤ Theory.{0}, read R X = exchangeLoop.theory p := by
  rintro ⟨X,hX⟩
  have h := read_equation R X relation
  rw [hX] at h
  change 𝟙 theory ≫ Theory.ofInterpretation (perm true) = 𝟙 theory at h
  rw [Category.id_comp] at h
  exact Bool.false_ne_true (perm_injective ((labels.word_id .star).trans h.symm))

/-- On the same presented loop the identity extends to a functor, whereas
no choice of enumerations supplies the missing chart of Theorem 8.12. -/
theorem chart_test :
    Nonempty (diagram.FunctorTypes R) ∧ ¬ Nonempty (exchangeLoop.FunctorTypes R) := by
  refine ⟨⟨⟨graph, pairTests.equations, fun _ =>
    ⟨(CategoryTheory.Functor.const _).obj theory, rfl⟩⟩⟩, ?_⟩
  rintro ⟨T⟩
  exact no_exchange_chart .star (T.chart .star)

/-- The two positions of the fixed diagram in the naturality test of Theorem 8.12. -/
structure Position where
  /-- Select which component to change in the failed identification. -/
  bit : Bool
  deriving DecidableEq

/-- One generator per ordered pair lets us compare the two named positions. -/
instance : Quiver Position where Hom _ _ := Unit

/-- The free shape imposes no additional path equations in the naturality test. -/
def K : HomRel (Paths Position) := fun {_ _} _ _ => False

/-- Use the same identity translation as the successful loop at every generator. -/
def constantDiagram : Diagram labels Name Position where
  index _ := 𝟭 _
  word p _ := diagram.word p generator
  square f _ := diagram.square f generator

/-- The constant theory functor supplies the ambient index of Theorem 8.12. -/
def constantTypes : constantDiagram.FunctorTypes K where
  graph := {
    vertices := ⟨[⟨false⟩,⟨true⟩], by rintro ⟨b⟩; cases b <;> simp⟩
    vertexEq := inferInstance
    arrows _ _ := single
    arrowEq _ _ := inferInstanceAs (DecidableEq Unit) }
  equations := ⟨[], fun e => False.elim e.2.2.property⟩
  chart _ := ⟨(CategoryTheory.Functor.const _).obj theory, rfl⟩

/-- Use the actual singleton models and identity tables at both positions.
The two identity components give the natural identification of Theorem 8.12. -/
def constantPins : Diagram.FixedTypes constantTypes (𝟭 (Shape K)) where
  graph := constantTypes.graph
  route e := Quiver.Path.nil.cons e.2.2
  route_eq _ := rfl
  values := {
    node _ := node
    word _ := prescribed.values.word generator
    state _ := prescribed.values.state generator }
  lawful e := False.elim e.2.2.property
  pin _ _ := false
  natural _ := by
    refine ⟨assembleEdges _ _ (fun _ => Iso.refl theory) (fun _ => ?_), fun _ => ?_⟩
    · exact (congrArg (fun h => h ≫ 𝟙 theory) (Category.id_comp (𝟙 theory))).trans
        (congrArg (fun h => 𝟙 theory ≫ h) (Category.id_comp (𝟙 theory))).symm
    · exact (labels.word_id .star).symm

/-- The arrow from the first position to the second forces the components
to agree. Exchanging only the second pair of sorts prevents the natural
isomorphism required by Theorem 8.12 itself. -/
theorem no_mixed_components (p : Name) :
    ¬ ∃ γ : 𝟭 (Shape K) ⋙ constantTypes.ambient p ≅
        lift K constantPins.values.quiver constantPins.lawful ⋙
          Pseudofunctor.CoGrothendieck.forget Theory.modelSemantics.{0}.toPseudoFunctor',
      ∀ a, (γ.app (vertex K a)).hom =
        (labels.theoryIso (i := .star) (j := .star) a.bit).hom := by
  rintro ⟨γ,hγ⟩
  have h := γ.hom.naturality (edge K (a := ⟨false⟩) (b := ⟨true⟩) ())
  change (𝟙 theory ≫ 𝟙 theory) ≫ (γ.app (vertex K ⟨true⟩)).hom =
    (γ.app (vertex K ⟨false⟩)).hom ≫ (𝟙 theory ≫ 𝟙 theory) at h
  rw [hγ, hγ] at h
  change (𝟙 theory ≫ 𝟙 theory) ≫ Theory.ofInterpretation (perm true) =
    Theory.ofInterpretation (perm false) ≫ (𝟙 theory ≫ 𝟙 theory) at h
  rw [Category.id_comp, Category.id_comp, Category.comp_id] at h
  exact Bool.false_ne_true (perm_injective h.symm)

/-- The same fixed tables of Theorem 23.2 support the two identities.
No alternative choice of generator routes can make the mixed pins natural. -/
theorem natural_test :
    (∃ F : Diagram.FixedTypes constantTypes (𝟭 (Shape K)),
      F.values = constantPins.values ∧ ∀ p a, F.pin p a = false) ∧
    ¬ ∃ F : Diagram.FixedTypes constantTypes (𝟭 (Shape K)),
      F.values = constantPins.values ∧ ∀ p a, F.pin p a = a.bit := by
  refine ⟨⟨constantPins, rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨⟨G, route, hroute, values, lawful, pin, natural⟩, hvalues, hpin⟩
  change values = constantPins.values at hvalues
  subst values
  obtain ⟨γ,hγ⟩ := natural .star
  apply no_mixed_components .star
  refine ⟨γ, fun a => ?_⟩
  change ∀ p a, pin p a = a.bit at hpin
  rw [hγ, hpin]

end SHIGURE.FiniteDetermination.Search.DiagramExamples.Types
