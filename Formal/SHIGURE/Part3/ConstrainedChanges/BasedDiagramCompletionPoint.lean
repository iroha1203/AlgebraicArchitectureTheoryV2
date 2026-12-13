import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily

/-! # One original fixed completion over a pointed coefficient category

## Implementation notes

The structural arrows transport the single prescribed fixed diagram to all
coefficient objects. The pseudofunctor's compositor along each structural
triangle then supplies the comparison. Independently chosen fixed diagrams
at each coefficient would require a separate comparison and coherence data.
-/

universe r hr u v j hj k hk c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The structural coefficient arrows over one original base. The algebra
and arbitrary scheme versions below construct them from their actual data. -/
structure CompletionCoefficientAnchor (B : Type r) [Category.{hr} B] where
  base : B
  arrow : ∀ X, base ⟶ X
  triangle : ∀ {X Y} (f : X ⟶ Y), arrow X ≫ f = arrow Y
  arrow_base : arrow base = 𝟙 base

/-- A single originally specified initial coefficient object supplies its
canonical structural arrows and every commuting triangle. -/
def completionCoefficientAnchorOfInitial {B : Type r} [Category.{hr} B]
    {base : B} (initial : IsInitial base) : CompletionCoefficientAnchor B where
  base := base
  arrow := initial.to
  triangle _ := initial.hom_ext _ _
  arrow_base := initial.hom_ext _ _

/-- The original coefficient-algebra point uses the same structural maps
as the existing algebra-based completion family. -/
def algebraCompletionCoefficientAnchor (R : Type r) [CommRing R] :
    CompletionCoefficientAnchor (CommAlgCat.{r} R) where
  base := CommAlgCat.of R R
  arrow := coefficientStructureMap
  triangle := coefficientStructureMap_comp
  arrow_base := by ext

variable {B : Type r} [Category.{hr} B] (anchor : CompletionCoefficientAnchor B)
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  (a : M.obj (.mk anchor.base))

/-- For Theorem 8.12, step 5, lift the anchor's commuting triangle to the locally discrete base so
the compositor transports the fixed realization. -/
private theorem completionCoefficientTriangle {X Y : B} (f : X ⟶ Y) :
    (anchor.arrow X).toLoc ≫ f.toLoc = (anchor.arrow Y).toLoc :=
  congrArg (fun t => t.toLoc) (anchor.triangle f)

/-- Transport the original fixed realization with the given pseudofunctor
compositor at the actual coefficient triangle. -/
def basedCompletionRealizationComparison {X Y : B} (f : X ⟶ Y) :
    (M.map (anchor.arrow Y).toLoc).toFunctor.obj a ≅
      (M.map f.toLoc).toFunctor.obj ((M.map (anchor.arrow X).toLoc).toFunctor.obj a) :=
  (Cat.Hom.toNatIso (M.mapComp' (anchor.arrow X).toLoc f.toLoc
    (anchor.arrow Y).toLoc (completionCoefficientTriangle anchor f))).app a

/-- The original fixed diagram generates the point over each coefficient
object by its original structural arrow. -/
def basedCompletionRealizationPoint :
    FamilyComparison (terminalGroupoidFamily (B := B)) M where
  app X := (Functor.const _).obj ((M.map (anchor.arrow X).toLoc).toFunctor.obj a)
  naturality f := NatIso.ofComponents (fun _ => basedCompletionRealizationComparison anchor M a f)
    (by intros; simp)
  unit := by
    intro X x
    dsimp [basedCompletionRealizationComparison]
    rw [M.mapComp'_comp_id_hom]
    simp
  composition := by
    intro X Y Z f g x
    have law := M.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom
      (anchor.arrow X).toLoc f.toLoc g.toLoc (anchor.arrow Y).toLoc
      (f ≫ g).toLoc (anchor.arrow Z).toLoc
      (completionCoefficientTriangle anchor f) rfl (completionCoefficientTriangle anchor (f ≫ g))
    have app := congrArg (fun t => t.toNatTrans.app a) law
    have comp : M.mapComp' f.toLoc g.toLoc (f ≫ g).toLoc rfl = M.mapComp f.toLoc g.toLoc :=
      M.mapComp'_eq_mapComp f.toLoc g.toLoc
    rw [comp] at app
    dsimp [basedCompletionRealizationComparison] at app ⊢
    simpa only [Category.comp_id, Category.id_comp] using app

/-- Read the actual realization at a coefficient object along its original structural arrow. -/
theorem basedCompletionRealizationPoint_app_obj (X : B)
    (x : (terminalGroupoidFamily (B := B)).obj (.mk X)) :
    ((basedCompletionRealizationPoint anchor M a).app X).obj x =
      (M.map (anchor.arrow X).toLoc).toFunctor.obj a := rfl

/-- The point comparison uses the original structural-triangle compositor. -/
theorem basedCompletionRealizationPoint_naturality_hom_app {X Y : B} (f : X ⟶ Y)
    (x : (terminalGroupoidFamily (B := B)).obj (.mk X)) :
    ((basedCompletionRealizationPoint anchor M a).naturality f).hom.app x =
      (M.mapComp' (anchor.arrow X).toLoc f.toLoc (anchor.arrow Y).toLoc
        (congrArg (fun t => t.toLoc) (anchor.triangle f))).hom.toNatTrans.app a := rfl

/-- The original base realization is recovered by the native coefficient
unit, since the structure arrow at the base is the identity. -/
def basedCompletionRealizationPointAtBase :
    ((basedCompletionRealizationPoint anchor M a).app anchor.base).obj ⟨PUnit.unit⟩ ≅ a :=
  (Cat.Hom.toNatIso (M.mapId' (anchor.arrow anchor.base).toLoc
    (congrArg (fun f => f.toLoc) anchor.arrow_base))).app a

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (records : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  (readout : FamilyComparison records (diagramGroupoidFamily M J))
  (ι : K ⥤ J) (fixed : K ⥤ M.obj (.mk anchor.base))

/-- Take the original admitted record fiber over the entire fixed K-diagram
generated from its single base realization. -/
def basedDiagramRecordEndpointFamily :=
  endpointChangeFamily records (diagramGroupoidFamily M K)
    (readout.comp (diagramRestrictionFamilyComparison M J ι))
    (basedCompletionRealizationPoint anchor (diagramGroupoidFamily M K) (Core.mk fixed))

/-- Present the native based record category as the first endpoint pullback. -/
theorem basedDiagramRecordEndpointFamily_eq :
    basedDiagramRecordEndpointFamily anchor M records readout ι fixed =
      endpointChangeFamily records (diagramGroupoidFamily M K)
        (readout.comp (diagramRestrictionFamilyComparison M J ι))
        (basedCompletionRealizationPoint anchor (diagramGroupoidFamily M K) (Core.mk fixed)) := rfl

end SHIGURE.ConstrainedChanges
end
