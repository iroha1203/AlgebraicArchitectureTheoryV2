import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFibers

/-! # Completion of an arbitrary fixed diagram (Theorem 22.5)

No condition on the shape forces diagram edges to be invertible.
The fixed comparison is a natural isomorphism on the entire fixed
subdiagram. A different named realization can be selected by an explicit
isomorphism, with both directions retained at every fixed vertex.

## Implementation notes

Definition 8.11 restricts a whole diagram along the prescribed functor.
Postcomposition therefore acts on all generators and relations at once. Retaining a
list of objectwise identifications would lose their naturality with respect to
nonidentity fixed arrows.
-/

noncomputable section

universe u v w z r s t h

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Functor ConstrainedChanges

namespace Diagrams

variable {J : Type u} [Category.{v} J] {K : Type w} [Category.{z} K]
  {C : Type r} [Category.{s} C] {D : Type t} [Category.{h} D]
  (ι : K ⥤ J) (d : K ⥤ C) (F : C ⥤ D) {d' : K ⥤ D} (δ : d ⋙ F ≅ d')

/-- Read the actual groupoid of all completions, transporting the fixed
identification through the given naming of the local fixed diagram. -/
def reading : DiagramCompletion ι d ⥤ DiagramCompletion ι d' :=
  endpointFiberMap (((whiskeringRight J C D).obj F).core)
    (((whiskeringRight K C D).obj F).core) (diagramPostcomposeRestrictionIso ι F)
    (Core.mk d) (Core.mk d') (Core.isoMk δ)

/-- Literal reading of the fixed diagram uses precisely the functor of Chapter 8. -/
theorem reading_refl :
    reading ι d F (Iso.refl _) = diagramCompletionPostcompose ι d F := rfl

/-- The ambient diagram in the completion is transported by ordinary postcomposition. -/
theorem diagram (x : DiagramCompletion ι d) :
    ((reading ι d F δ).obj x).fst.of = x.fst.of ⋙ F := rfl

/-- The two graphs of the fixed comparison on each fixed vertex. -/
theorem identification (x : DiagramCompletion ι d) (k : K) :
    let m := fixedIdentification ι d' ((reading ι d F δ).obj x)
    let n := fixedIdentification ι d x
    m.hom.app k = F.map (n.hom.app k) ≫ δ.hom.app k ∧
      m.inv.app k = δ.inv.app k ≫ F.map (n.inv.app k) := by
  change 𝟙 _ ≫ F.map ((fixedIdentification ι d x).hom.app k) ≫ δ.hom.app k = _ ∧
    (δ.inv.app k ≫ F.map ((fixedIdentification ι d x).inv.app k)) ≫ 𝟙 _ = _
  simp only [Category.id_comp,Category.comp_id,and_self]

/-- Both directions of every completion comparison are the prescribed maps. -/
theorem comparison {x y : DiagramCompletion ι d} (f : x ⟶ y) (j : J) :
    let t := ((reading ι d F δ).map f).fst.iso
    t.hom.app j = F.map (f.fst.iso.hom.app j) ∧
      t.inv.app j = F.map (f.fst.iso.inv.app j) := ⟨rfl,rfl⟩

/-- Reflection of the fixed condition on arbitrary diagram comparisons. -/
theorem fixed_iff [F.Faithful] (x y : DiagramCompletion ι d) (a : x.fst.of ≅ y.fst.of) :
    isoWhiskerLeft ι (isoWhiskerRight a F) ≪≫
      fixedIdentification ι d' ((reading ι d F δ).obj y) =
      fixedIdentification ι d' ((reading ι d F δ).obj x) ↔
    isoWhiskerLeft ι a ≪≫ fixedIdentification ι d y = fixedIdentification ι d x := by
  constructor
  · intro eq
    apply Iso.ext
    ext k
    have hk := congrArg (fun i => i.hom.app k) eq
    change F.map (a.hom.app (ι.obj k)) ≫
      (fixedIdentification ι d' ((reading ι d F δ).obj y)).hom.app k =
        (fixedIdentification ι d' ((reading ι d F δ).obj x)).hom.app k at hk
    rw [(identification ι d F δ y k).1,(identification ι d F δ x k).1,
      ← Category.assoc,cancel_mono,← F.map_comp] at hk
    exact F.map_injective hk
  · intro eq
    apply Iso.ext
    ext k
    have hk := congrArg (fun i => i.hom.app k) eq
    change F.map (a.hom.app (ι.obj k)) ≫
      (fixedIdentification ι d' ((reading ι d F δ).obj y)).hom.app k =
        (fixedIdentification ι d' ((reading ι d F δ).obj x)).hom.app k
    rw [(identification ι d F δ y k).1,(identification ι d F δ x k).1,
      ← Category.assoc,← F.map_comp]
    exact congrArg (fun q => F.map q ≫ δ.hom.app k) hk

variable (N : C ≌ D)

/-- Postcomposition on the cores of functor categories is an equivalence
even when the diagrams and the fixed shape are infinite. -/
def core (J : Type u) [Category.{v} J] : Core (J ⥤ C) ≌ Core (J ⥤ D) :=
  (N.congrRight (E := J)).core

/-- The two pullback legs recover all diagrams, identifications and arrows. -/
theorem isEquivalence (e : d ⋙ N.functor ≅ d') : (reading ι d N.functor e).IsEquivalence := by
  letI : ((whiskeringRight J C D).obj N.functor).core.IsEquivalence :=
    (core N J).isEquivalence_functor
  letI : ((whiskeringRight K C D).obj N.functor).core.IsEquivalence :=
    (core N K).isEquivalence_functor
  exact Endpoint.isEquivalence _ _ (diagramPostcomposeRestrictionIso ι N.functor)
    (Core.mk d) (Core.mk d') (Core.isoMk e)

/-- In particular, the original transport of all completions is itself an equivalence. -/
theorem postcompose_isEquivalence :
    (diagramCompletionPostcompose ι d N.functor).IsEquivalence := by
  rw [← reading_refl]
  exact isEquivalence ι d N (Iso.refl _)

end Diagrams

end SHIGURE.Reconstruction.Relative
