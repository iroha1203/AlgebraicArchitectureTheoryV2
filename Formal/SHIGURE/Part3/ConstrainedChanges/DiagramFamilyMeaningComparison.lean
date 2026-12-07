import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily

/-! # Original meaning comparisons on arbitrary diagram families

Actual semantic comparisons and their original modifications induce comparisons
on the complete diagram groupoids. The family unit/composition equations are
proved at each original vertex. D1 supplies the shape/meaning comparison.

Implementation notes: no finished diagram-family comparison or χ is an input.
The native set-context consumer uses the completed main context coefficient
family and reads its actual declaration-restriction square at every diagram
vertex. Ordinary diagram edges, including noninvertible state maps, remain
part of the complete postcomposed functor.
-/

universe b hb j hj k hk u v s hs
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section OriginalMeaningComparison
variable {B : Type b} [Category.{hb} B]
  {M N : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
  (J : Type j) [Category.{hj} J]

/-- Generate diagram-family comparison and its coherence from the original semantic comparison. -/
def diagramFamilyComparison (α : FamilyComparison M N) :
    FamilyComparison (diagramGroupoidFamily M J) (diagramGroupoidFamily N J) where
  app b := diagramMeaningTransport J (α.app b)
  naturality f := diagramMeaningTransportIso J (α.naturality f)
  unit b D := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (α.naturality (𝟙 b)).hom.app (D.of.obj i) ≫
        (((Cat.Hom.toNatIso ((diagramGroupoidFamily N J).mapId (.mk b))).hom.app
          ((diagramMeaningTransport J (α.app b)).obj D)).iso.hom.app i) =
      (α.app b).map
        ((((Cat.Hom.toNatIso ((diagramGroupoidFamily M J).mapId (.mk b))).hom.app D).iso.hom.app i))
    rw [diagramGroupoidFamily_unit_component, diagramGroupoidFamily_unit_component]
    exact α.unit b (D.of.obj i)
  composition {a b c} f g D := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (α.naturality (f ≫ g)).hom.app (D.of.obj i) ≫
        (((Cat.Hom.toNatIso ((diagramGroupoidFamily N J).mapComp f.toLoc g.toLoc)).hom.app
          ((diagramMeaningTransport J (α.app a)).obj D)).iso.hom.app i) =
      (α.app c).map
          ((((Cat.Hom.toNatIso ((diagramGroupoidFamily M J).mapComp f.toLoc g.toLoc)).hom.app D).iso.hom.app i)) ≫
        (α.naturality g).hom.app ((M.map f.toLoc).toFunctor.obj (D.of.obj i)) ≫
        (N.map g.toLoc).toFunctor.map ((α.naturality f).hom.app (D.of.obj i))
    rw [diagramGroupoidFamily_comp_component, diagramGroupoidFamily_comp_component]
    exact α.composition f g (D.of.obj i)

/-- Every original ordinary diagram edge is acted on by the actual semantic component. -/
theorem diagramFamilyComparison_edge (α : FamilyComparison M N) (b : B)
    (D : Core (J ⥤ M.obj (.mk b))) {i l : J} (f : i ⟶ l) :
    (((diagramFamilyComparison J α).app b).obj D).of.map f =
      (α.app b).map (D.of.map f) := rfl

/-- The generated diagram χ is the original semantic χ at each original vertex. -/
theorem diagramFamilyComparison_naturality_component (α : FamilyComparison M N)
    {b c : B} (f : b ⟶ c) (D : Core (J ⥤ M.obj (.mk b))) (i : J) :
    (((diagramFamilyComparison J α).naturality f).hom.app D).iso.hom.app i =
      (α.naturality f).hom.app (D.of.obj i) := rfl

/-- Read an original invertible semantic modification at one base object. -/
private def meaningModificationComponent {η θ : M ⟶ N}
    (e : η ≅ θ) (b : LocallyDiscrete B) : η.app b ≅ θ.app b where
  hom := e.hom.as.app b
  inv := e.inv.as.app b
  hom_inv_id := congrArg (fun z : η ⟶ η => z.as.app b) e.hom_inv_id
  inv_hom_id := congrArg (fun z : θ ⟶ θ => z.as.app b) e.inv_hom_id

/-- Original invertible semantic modifications lift to actual diagram-family modifications. -/
def diagramFamilyModification {η θ : M ⟶ N} (e : η ≅ θ) :
    (show diagramGroupoidFamily M J ⟶ diagramGroupoidFamily N J from
      (diagramFamilyComparison J (FamilyComparison.ofStrong η)).toStrong) ≅
    (show diagramGroupoidFamily M J ⟶ diagramGroupoidFamily N J from
      (diagramFamilyComparison J (FamilyComparison.ofStrong θ)).toStrong) :=
  Pseudofunctor.StrongTrans.isoMk
    (F := diagramGroupoidFamily M J) (G := diagramGroupoidFamily N J)
    (η := (diagramFamilyComparison J (FamilyComparison.ofStrong η)).toStrong)
    (θ := (diagramFamilyComparison J (FamilyComparison.ofStrong θ)).toStrong)
    (fun b => Cat.Hom.isoMk (diagramMeaningTransportIso J
      (Cat.Hom.toNatIso (meaningModificationComponent e b)))) (by
        intro b c f
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext D
        apply Core.hom_ext
        apply NatTrans.ext
        funext i
        have law := e.hom.as.naturality f
        simpa only [diagramFamilyComparison, FamilyComparison.toStrong,
          FamilyComparison.ofStrong, diagramMeaningTransportIso, diagramMeaningTransport,
          meaningModificationComponent] using
          congrArg (fun z => z.toNatTrans.app (D.of.obj i)) law)

/-- The lifted modification retains the whole original modification at every vertex. -/
theorem diagramFamilyModification_component {η θ : M ⟶ N}
    (e : η ≅ θ) (b : B) (D : Core (J ⥤ M.obj (.mk b))) (i : J) :
    (((diagramFamilyModification J e).hom.as.app (.mk b)).toNatTrans.app D).iso.hom.app i =
      (e.hom.as.app (.mk b)).toNatTrans.app (D.of.obj i) := rfl

variable {K : Type k} [Category.{hk} K] (ι : K ⥤ J)

/-- Shape restriction and original meaning transport use the existing D1 comparison, not a supplied χ. -/
def diagramFamilyShapeMeaningIso (α : FamilyComparison M N) (b : B) :
    (diagramFamilyComparison J α).app b ⋙ diagramRestriction ι ≅
      diagramRestriction ι ⋙ (diagramFamilyComparison K α).app b :=
  diagramPostcomposeRestrictionIso ι (α.app b)

/-- The actual shape/meaning χ is the identity associator at each original restricted vertex. -/
theorem diagramFamilyShapeMeaningIso_component (α : FamilyComparison M N) (b : B)
    (D : Core (J ⥤ M.obj (.mk b))) (i : K) :
    (((diagramFamilyShapeMeaningIso J ι α b).hom.app D).iso.hom.app i) =
      𝟙 ((α.app b).obj (D.of.obj (ι.obj i))) := rfl

end OriginalMeaningComparison

section NativeSetContext
open SHIGURE.SemanticChanges
open SHIGURE.SemanticChanges.SetTheory
open SHIGURE.DeclarationContext
variable {I : Type s} [Category.{hs} I] (D : SetTheory.ChosenInterpretations.{u} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (J : Type j) [Category.{hj} J]

/-- Actual declaration-context restriction on all native set-model diagrams, generated from the original row. -/
def nativeSetContextDiagramComparison :
    FamilyComparison
      (diagramGroupoidFamily (D.contextCoefficientFamily.obj (.mk (op V))) J)
      (diagramGroupoidFamily (D.contextCoefficientFamily.obj (.mk (op U))) J) :=
  diagramFamilyComparison J
    (FamilyComparison.ofStrong (D.contextCoefficientFamily.map (homOfLE inside).op.toLoc))

/-- The whole transported diagram uses the original native selected-model reduct. -/
theorem nativeSetContextDiagramComparison_diagram (i : I)
    (A : Core (J ⥤ Model (Selected.theory (V.val i)))) :
    (((nativeSetContextDiagramComparison D inside J).app (op i)).obj A).of =
      A.of ⋙ Selected.modelRestriction (inside i) := rfl

/-- Native context/theory χ is consumed at every diagram vertex, with the original all-model square. -/
theorem nativeSetContextDiagramComparison_interchange {i l : I} (f : i ⟶ l)
    (A : Core (J ⥤ Model (Selected.theory (V.val l)))) (a : J) :
    ((((nativeSetContextDiagramComparison D inside J).naturality f.op).hom.app A).iso.hom.app a) =
      (eqToIso (D.model_restriction_square inside f)).hom.app (A.of.obj a) := by
  change (D.contextCoefficientFamily.interchange (homOfLE inside).op f).hom.app (A.of.obj a) = _
  rw [D.contextCoefficientFamily_interchange inside f]

end NativeSetContext
end SHIGURE.ConstrainedChanges
