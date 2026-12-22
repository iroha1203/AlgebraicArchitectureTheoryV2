import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTestedRows
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeGluing
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagrams

/-! # Assembly of marked changes and diagram completions (Theorem 22.5)

## Implementation notes

Setting 22.4 retains a specified identification, including both of its graphs.
Choosing a representative by essential surjectivity could identify distinct
marks on one record. Use the inverse of the given row on the entire arrow or
diagram and lift the identification along the resulting counit. The second
leg is terminal in both constructions. Its comparison carries the prescribed
change of name of the fixed diagram.
-/

noncomputable section

universe u v b h m k

namespace SHIGURE.Reconstruction.Relative.Row

open CategoryTheory CategoryTheory.Functor ConstrainedChanges SemanticChanges

variable {X : Type u} [Category.{v} X] (N : Row X)

local notation "T" => CategoryTheory.Equivalence.refl (C := Discrete (PUnit : Type))

section Fixed

variable (p : EndpointChoice) (a : ModelGroupoid X)

local notation "B" => N.reading.core.functor
local notation "κ" => Endpoint.constant B a (N.reading.functor.core.obj a) (Iso.refl _)

/-- Theorem 22.5 for either marked endpoint of an unrestricted semantic change. -/
def fixed : EndpointFiber (p.functor X) a ≌
    EndpointFiber (p.functor N.tables) (N.reading.functor.core.obj a) :=
  Gluing.equivalence (Changes.all N.reading) B T (Changes.cell N.reading.functor p) κ

/-- The forward functor of `fixed` reads the mark by the original endpoint map. -/
theorem fixed_functor :
    (N.fixed p a).functor = Changes.fixed N.reading.functor p a := rfl

/-- The inverse of `fixed` lifts the entire local mark at the assembled arrow. -/
theorem fixed_inverse (x : EndpointFiber (p.functor N.tables) (N.reading.functor.core.obj a)) :
    let y := (N.fixed p a).inverse.obj x
    y.fst = (mapChanges N.reading.inverse).obj x.fst ∧
    y.iso = Pullback.glue (mapChanges N.reading.functor) B (𝟭 (Discrete PUnit.{1}))
      (Changes.cell N.reading.functor p) κ x
      ((Changes.all N.reading).counitIso.app x.fst) (Iso.refl _) :=
  ⟨rfl, rfl⟩

/-- The fixed identification reads back to the given mark after the specified
change of endpoint names in (22.6). -/
theorem fixed_identification
    (x : EndpointFiber (p.functor N.tables) (N.reading.functor.core.obj a)) :
    let y := (N.fixed p a).inverse.obj x
    (p.functor N.tables).mapIso ((Changes.all N.reading).counitIso.app x.fst) ≪≫ x.iso =
      (Changes.cell N.reading.functor p).app y.fst ≪≫ N.reading.functor.core.mapIso y.iso := by
  intro y
  apply Iso.ext
  refine (endpointFiber_hom_condition _ _ ((N.fixed p a).counit.app x)).trans ?_
  exact congrArg (fun f => (Changes.cell N.reading.functor p).hom.app y.fst ≫ f)
    (Category.comp_id (N.reading.functor.core.map y.iso.hom))

/-- Reading a comparison in `fixed` keeps its complete square of semantic arrows. -/
theorem fixed_map {x y : EndpointFiber (p.functor X) a} (f : x ⟶ y) :
    let g := (N.fixed p a).functor.map f
    g.fst = (mapChanges N.reading.functor).map f.fst ∧ g.snd = f.snd :=
  ⟨rfl, rfl⟩

/-- All endpoint-preserving comparisons are assembled by the specified inverse. -/
theorem fixed_inverse_map
    {x y : EndpointFiber (p.functor N.tables) (N.reading.functor.core.obj a)} (f : x ⟶ y) :
    let g := (N.fixed p a).inverse.map f
    g.fst = (mapChanges N.reading.inverse).map f.fst ∧ g.snd = f.snd :=
  Gluing.inverse_map (Changes.all N.reading) B T (Changes.cell N.reading.functor p) κ f

/-- The unit of `fixed` uses the chosen change of names on the original arrow. -/
theorem fixed_unit (x : EndpointFiber (p.functor X) a) :
    let f := (N.fixed p a).unit.app x
    f.fst = (Changes.all N.reading).unit.app x.fst ∧ f.snd = 𝟙 x.snd :=
  Gluing.unit (Changes.all N.reading) B T (Changes.cell N.reading.functor p) κ x

/-- The counit of `fixed` uses the chosen change of names on the local arrow. -/
theorem fixed_counit (x : EndpointFiber (p.functor N.tables) (N.reading.functor.core.obj a)) :
    let f := (N.fixed p a).counit.app x
    f.fst = (Changes.all N.reading).counit.app x.fst ∧ f.snd = 𝟙 x.snd :=
  ⟨rfl, rfl⟩

end Fixed

section Completion

variable {J : Type b} [Category.{h} J] {K : Type m} [Category.{k} K]
  (ι : K ⥤ J) (d : K ⥤ X) (d' : K ⥤ N.tables) (δ : d ⋙ N.reading.functor ≅ d')

local notation "B" => CategoryTheory.Equivalence.functor (Diagrams.core N.reading K)
local notation "κ" => Endpoint.constant B (Core.mk d) (Core.mk d') (Core.isoMk δ)

/-- Theorem 22.5 for all completions of Definition 8.11, allowing the
specified local name `δ` of the fixed diagram. -/
def completion : DiagramCompletion ι d ≌ DiagramCompletion ι d' :=
  Gluing.equivalence (Diagrams.core N.reading J) B T
    (diagramPostcomposeRestrictionIso ι N.reading.functor) κ

/-- The original postcomposition and the given local name determine the forward functor. -/
theorem completion_functor :
    (N.completion ι d d' δ).functor = Diagrams.reading ι d N.reading.functor δ := rfl

/-- Assembly restores the diagram on all edges and lifts the fixed natural
isomorphism at precisely that diagram. -/
theorem completion_inverse (x : DiagramCompletion ι d') :
    let y := (N.completion ι d d' δ).inverse.obj x
    y.fst = Core.mk (x.fst.of ⋙ N.reading.inverse) ∧
    y.iso = Pullback.glue (Diagrams.core N.reading J).functor B (𝟭 (Discrete PUnit.{1}))
      (diagramPostcomposeRestrictionIso ι N.reading.functor) κ x
      ((Diagrams.core N.reading J).counitIso.app x.fst) (Iso.refl _) :=
  ⟨rfl, rfl⟩

/-- Equation (8.2) for the restored completion determines both directions of
the local identification, including the specified renaming `δ`. -/
theorem completion_identification (x : DiagramCompletion ι d') :
    let y := (N.completion ι d d' δ).inverse.obj x
    isoWhiskerLeft ι ((Diagrams.core N.reading J).counit.app x.fst).iso ≪≫
      fixedIdentification ι d' x =
      (Functor.associator ι y.fst.of N.reading.functor).symm ≪≫
        isoWhiskerRight (fixedIdentification ι d y) N.reading.functor ≪≫ δ :=
  diagramCompletion_comparison ι d' ((N.completion ι d d' δ).counit.app x)

/-- The two graphs of Setting 22.4 at each fixed vertex. The change of name
acts last on the forward graph and first on the backward graph. -/
theorem completion_identification_app (x : DiagramCompletion ι d') (i : K) :
    let α := fixedIdentification ι d ((N.completion ι d d' δ).inverse.obj x)
    let β := fixedIdentification ι d' x
    let ε := N.reading.counitIso.app (x.fst.of.obj (ι.obj i))
    ε.hom ≫ β.hom.app i = N.reading.functor.map (α.hom.app i) ≫ δ.hom.app i ∧
      β.inv.app i ≫ ε.inv = δ.inv.app i ≫ N.reading.functor.map (α.inv.app i) := by
  intro α β ε
  have h := N.completion_identification ι d d' δ x
  constructor
  · have e := congrArg (fun f => f.hom.app i) h
    change (𝟙 _ ≫ ε.hom ≫ 𝟙 _) ≫ β.hom.app i =
      𝟙 _ ≫ N.reading.functor.map (α.hom.app i) ≫ δ.hom.app i at e
    simpa only [Category.id_comp, Category.comp_id] using e
  · have e := congrArg (fun f => f.inv.app i) h
    change β.inv.app i ≫ ((𝟙 _ ≫ ε.inv) ≫ 𝟙 _) =
      (δ.inv.app i ≫ N.reading.functor.map (α.inv.app i)) ≫ 𝟙 _ at e
    simpa only [Category.id_comp, Category.comp_id] using e

/-- The comparison of completions is read by postcomposition on all vertices. -/
theorem completion_map {x y : DiagramCompletion ι d} (f : x ⟶ y) :
    let g := (N.completion ι d d' δ).functor.map f
    g.fst = (Diagrams.core N.reading J).functor.map f.fst ∧ g.snd = f.snd :=
  ⟨rfl, rfl⟩

/-- The inverse of `completion` uses the supplied inverse on every comparison. -/
theorem completion_inverse_map {x y : DiagramCompletion ι d'} (f : x ⟶ y) :
    let g := (N.completion ι d d' δ).inverse.map f
    g.fst = (Diagrams.core N.reading J).inverse.map f.fst ∧ g.snd = f.snd :=
  Gluing.inverse_map (Diagrams.core N.reading J) B T
    (diagramPostcomposeRestrictionIso ι N.reading.functor) κ f

/-- The unit of `completion` is the stipulated comparison on the original diagram. -/
theorem completion_unit (x : DiagramCompletion ι d) :
    let f := (N.completion ι d d' δ).unit.app x
    f.fst = (Diagrams.core N.reading J).unit.app x.fst ∧ f.snd = 𝟙 x.snd :=
  Gluing.unit (Diagrams.core N.reading J) B T
    (diagramPostcomposeRestrictionIso ι N.reading.functor) κ x

/-- The counit of `completion` is the stipulated comparison on the local diagram. -/
theorem completion_counit (x : DiagramCompletion ι d') :
    let f := (N.completion ι d d' δ).counit.app x
    f.fst = (Diagrams.core N.reading J).counit.app x.fst ∧ f.snd = 𝟙 x.snd :=
  ⟨rfl, rfl⟩

end Completion

end SHIGURE.Reconstruction.Relative.Row
