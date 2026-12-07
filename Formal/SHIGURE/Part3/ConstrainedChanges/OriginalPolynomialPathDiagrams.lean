import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialTotalArrows

/-! # All-algebra path readout through labelled state functions

The ordinary native path functor is the existing Paths.lift of original H.
Its unit/composition are supplied by that functor. The independent linear
pathFamily is compared only after applying the existing all-algebra Points
functor; no native total pathChange arrow or CoGrothendieck cons is rebuilt.
-/

universe u w
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section LabelledLinearFamilies
variable {R : Type u} [CommRing R]
  {σ τ υ : Type u} {m : σ → ℕ} {n : τ → ℕ} {q : υ → ℕ}

/-- The same original finite-free vector, retaining its original sort label. -/
abbrev labelledLinearPoints (m : σ → ℕ) (S : Type u) := Σ s : σ, Fin (m s) → S

/-- A raw natural linear family acts on the original labelled vectors.
There are no model Laws, native morphisms or coefficient comparisons in this definition. -/
def labelledLinearMap (f : σ → τ) (H : NaturalLinearStateFamily R f m n)
    (S : Type u) [CommRing S] [Algebra R S] :
    labelledLinearPoints m S → labelledLinearPoints n S
  | ⟨s, x⟩ => ⟨f s, H.app S s x⟩

/-- The original identity linear family fixes every labelled point. -/
theorem labelledLinearMap_identity (m : σ → ℕ)
    (S : Type u) [CommRing S] [Algebra R S] :
    labelledLinearMap id (identityLinearStateFamily R m) S = id := by
  funext ⟨s, x⟩
  rfl

/-- Raw labelled linear maps compose before any native model is substituted. -/
theorem labelledLinearMap_composition {f : σ → τ} {g : τ → υ}
    (H : NaturalLinearStateFamily R f m n) (G : NaturalLinearStateFamily R g n q)
    (S : Type u) [CommRing S] [Algebra R S] :
    labelledLinearMap (g ∘ f) (G.comp H) S =
      labelledLinearMap g G S ∘ labelledLinearMap f H S := by
  funext ⟨s, x⟩
  exact congrArg (fun y : Fin (q (g (f s))) → S =>
    (⟨g (f s), y⟩ : labelledLinearPoints q S))
      (NaturalLinearStateFamily.comp_app G H S s x)

/-- Changing a typed interpretation along equality changes neither the
original sort-labelled map nor its vector. This pure cast calculation has no model data. -/
theorem labelledLinearMap_cast {I : Type w} (sorts : I → σ → τ)
    {i j : I} (same : i = j) (H : NaturalLinearStateFamily R (sorts i) m n)
    (S : Type u) [CommRing S] [Algebra R S] :
    labelledLinearMap (sorts j)
      (cast (congrArg (fun z : I => NaturalLinearStateFamily R (sorts z) m n) same) H) S =
        labelledLinearMap (sorts i) H S := by
  cases same
  rfl

end LabelledLinearFamilies

section RawLinearPaths
variable {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k)
  (H : (e : P.shape.Edge) → NaturalLinearStateFamily R (P.interpretation e).onSort
    (P.rank e.1) (P.rank e.2.1))
  (S : Type u) [CommRing S] [Algebra R S]

/-- The original all-algebra pathFamily, read only as a labelled state function. -/
def rawLinearPathMap {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    labelledLinearPoints (P.rank a) S → labelledLinearPoints (P.rank b) S :=
  labelledLinearMap (P.pathInterpretation p).onSort (diagramPathFamily P H p) S

/-- The original pathFamily unit cast is erased at the labelled-point level. -/
theorem rawLinearPathMap_nil (a : P.shape.Vertex) :
    rawLinearPathMap P H S (Quiver.Path.nil : Quiver.Path a a) = id :=
  (labelledLinearMap_cast (fun i : Interpretation (P.theory a) (P.theory a) => i.onSort)
    (P.pathInterpretation_nil a).symm (identityLinearStateFamily R (P.rank a)) S).trans
      (labelledLinearMap_identity (P.rank a) S)

/-- The original pathFamily append is read at raw linear-family fvars.
The interpretation cast is erased before comparing ordinary point functions. -/
theorem rawLinearPathMap_cons {a b d : P.shape.Vertex} (p : Quiver.Path a b) (e : b ⟶ d) :
    rawLinearPathMap P H S (p.cons e) =
      labelledLinearMap (P.interpretation ⟨b, d, e⟩).onSort (H ⟨b, d, e⟩) S ∘ rawLinearPathMap P H S p :=
  (labelledLinearMap_cast (fun i : Interpretation (P.theory a) (P.theory d) => i.onSort)
    (P.pathInterpretation_cons p e).symm
    ((H ⟨b, d, e⟩).comp (diagramPathFamily P H p)) S).trans
      (labelledLinearMap_composition (diagramPathFamily P H p) (H ⟨b, d, e⟩) S)

/-- The raw original H generates its actual ordinary functor on labelled points. -/
def rawLinearPointPathFunctor : Paths P.shape.Vertex ⥤ Type u :=
  Paths.lift {
    obj v := labelledLinearPoints (P.rank v) S
    map e := labelledLinearMap (P.interpretation ⟨_, _, e⟩).onSort (H ⟨_, _, e⟩) S }

/-- Reading a generator of the raw point functor gives the original H. -/
theorem rawLinearPointPathFunctor_generator (e : P.shape.Edge) :
    (rawLinearPointPathFunctor P H S).map e.2.2.toPath =
      labelledLinearMap (P.interpretation e).onSort (H e) S :=
  Paths.lift_toPath _ _

/-- Every arbitrary-length raw path is read by the original pathFamily;
all induction occurs in Type-valued functions and the existing fvar path lemma. -/
theorem rawLinearPointPathFunctor_readout {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (rawLinearPointPathFunctor P H S).map p = rawLinearPathMap P H S p :=
  pathLift_readout (fun v => labelledLinearPoints (P.rank v) S)
    (fun {_ _} e => labelledLinearMap (P.interpretation ⟨_, _, e⟩).onSort (H ⟨_, _, e⟩) S)
    (rawLinearPathMap P H S) (rawLinearPathMap_nil P H S) (rawLinearPathMap_cons P H S) p

end RawLinearPaths

section NativePointPathReadout
variable {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k)
  (D : NaturalDiagramData P R)

/-- The actual ordinary native path functor is generated directly by the
original native H. All unit/composition and κ are those of the existing total category. -/
def ordinaryPolynomialPathDiagram :
    Paths P.shape.Vertex ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) :=
  Paths.lift {
    obj v := ⟨PolynomialTotalTerminals.diagramPolynomialTheory P v, ⟨P.rank v, D.models v⟩⟩
    map e := polynomialNativeTotalH
      (T := PolynomialTotalTerminals.diagramPolynomialTheory P _)
      (W := PolynomialTotalTerminals.diagramPolynomialTheory P _)
      (P.interpretation ⟨_, _, e⟩) (D.edge ⟨_, _, e⟩) }

/-- Each ordinary native generator is the original actual H, without
introducing a pathChange or any path-composition premise. -/
theorem ordinaryPolynomialPathDiagram_generator (e : P.shape.Edge) :
    (ordinaryPolynomialPathDiagram P D).map e.2.2.toPath =
      polynomialNativeTotalH (T := PolynomialTotalTerminals.diagramPolynomialTheory P e.1)
        (W := PolynomialTotalTerminals.diagramPolynomialTheory P e.2.1)
        (P.interpretation e) (D.edge e) :=
  Paths.lift_toPath _ _

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The actual ordinary functor followed by the existing all-algebra Points
functor agrees with the raw original point functor by its original generators. -/
theorem ordinaryPolynomialPathDiagram_pointFunctor :
    ordinaryPolynomialPathDiagram P D ⋙ PolynomialIndexedPoints.functor S =
      rawLinearPointPathFunctor P (fun e => (D.edge e).val) S := by
  refine Paths.ext_functor rfl ?_
  intro a b e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [Functor.comp_map, ordinaryPolynomialPathDiagram_generator P D ⟨a, b, e⟩,
    rawLinearPointPathFunctor_generator P (fun z => (D.edge z).val) S ⟨a, b, e⟩]
  exact polynomialNativeTotalH_pointFunction
    (T := PolynomialTotalTerminals.diagramPolynomialTheory P a)
    (W := PolynomialTotalTerminals.diagramPolynomialTheory P b)
    (P.interpretation ⟨a, b, e⟩) (D.edge ⟨a, b, e⟩) S

/-- Every original path is read on all labelled states by its original
linear pathFamily, through the genuine native ordinary path functor. -/
theorem ordinaryPolynomialPathDiagram_points {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    PolynomialIndexedPoints.map S ((ordinaryPolynomialPathDiagram P D).map p) =
      rawLinearPathMap P (fun e => (D.edge e).val) S p := by
  have h : HEq
      ((ordinaryPolynomialPathDiagram P D ⋙ PolynomialIndexedPoints.functor S).map p)
      ((rawLinearPointPathFunctor P (fun e => (D.edge e).val) S).map p) :=
    congr_arg_heq (fun F : Paths P.shape.Vertex ⥤ Type u => F.map p)
      (ordinaryPolynomialPathDiagram_pointFunctor P D S)
  have read : PolynomialIndexedPoints.map S ((ordinaryPolynomialPathDiagram P D).map p) =
      (rawLinearPointPathFunctor P (fun e => (D.edge e).val) S).map p :=
    eq_of_heq h
  exact read.trans (rawLinearPointPathFunctor_readout P (fun e => (D.edge e).val) S p)

end NativePointPathReadout
end SHIGURE.ConstrainedChanges
