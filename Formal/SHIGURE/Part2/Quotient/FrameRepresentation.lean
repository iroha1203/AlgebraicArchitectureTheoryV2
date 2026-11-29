import Formal.SHIGURE.Part2.Quotient.FrameSheaf
import Formal.SHIGURE.Part2.Quotient.FrameGroups
import Formal.SHIGURE.Part2.Quotient.FrameChartPoints
import Formal.SHIGURE.Part2.Recovery.RelativeTotalSheaf
import Formal.SHIGURE.Part2.Recovery.CopyingRepresentations

/-! # Scheme representation of the actual frame sheaf

Actual simultaneous carrier frames supply an open cover. The iterated
native pulled-back frame group represents the sheaf on each open chart;
the relative sheaf gluing theorem constructs the global scheme.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open SHIGURE.Copying

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The selected open neighborhood carries actual simultaneous frames,
as proved from the finite locally free carrier coefficients. -/
def frameTrivializingOpen [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (x : T) : T.Opens :=
  (exists_simultaneous_frames P rank E x).choose

/-- The selected simultaneous frame open contains its indexing point. -/
theorem mem_frameTrivializingOpen [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (x : T) :
    x ∈ frameTrivializingOpen P rank E x :=
  (exists_simultaneous_frames P rank E x).choose_spec.1

/-- The selected simultaneous frame on the chosen local neighborhood. -/
def frameTrivialization [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (x : T) :
    Frames P rank E (frameTrivializingOpen P rank E x).ι :=
  (exists_simultaneous_frames P rank E x).choose_spec.2.some

/-- The actual simultaneous frame neighborhoods form an open cover. -/
def frameTrivializingCover [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    Scheme.OpenCover.{u} T :=
  T.openCoverOfIsOpenCover (frameTrivializingOpen P rank E) (by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem_frameTrivializingOpen P rank E x⟩)

/-- On a chosen frame chart the actual iterated group pullback is the
representing scheme for all further carrier frames. -/
def localFrameRepresentingSpace [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (_E : SchemeRealization P rank b) (f : V ⟶ T) : Over V :=
  (groupBaseChange (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X

/-- The local representing space identifies exactly the original frame
sheaf sections, before assembling the natural representing isomorphism. -/
def localFrameSheafPointEquiv [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) (U : Over V) :
    (relativePoints V (localFrameRepresentingSpace P rank E f)).val.obj (op U) ≃
      ((Scheme.zariskiTopology.overMapPullback (Type u) f).obj (frameSheaf P rank E)).val.obj (op U) :=
  (relativePointsEquiv V U (localFrameRepresentingSpace P rank E f)).trans
    ((localFramePointEquiv P rank E f a U).trans
      (frameSheafPointsEquiv P rank E ((Over.map f).obj U)).symm)

/-- Each actual local frame chart represents the restriction of the full
frame sheaf, naturally on all test schemes over that chart. -/
private def localFrameSheafIsoOfNaturality [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f)
    (hnatural : ∀ {U W : Over V} (g : W ⟶ U)
      (x : U ⟶ localFrameRepresentingSpace P rank E f),
      localFramePointEquiv P rank E f a W (g ≫ x) =
        fun s => pullFrames P rank E ((Over.map f).obj U).hom g.left
          (localFramePointEquiv P rank E f a U x) s ≪≫
          (Scheme.Modules.pullbackCongr (Over.w ((Over.map f).map g))).app (E.obj.carrier s)) :
    relativePoints V (localFrameRepresentingSpace P rank E f) ≅
      (Scheme.zariskiTopology.overMapPullback (Type u) f).obj (frameSheaf P rank E) := by
  apply (fullyFaithfulSheafToPresheaf _ _).preimageIso
  refine NatIso.ofComponents (fun U => (localFrameSheafPointEquiv P rank E f a U.unop).toIso) ?_
  intro U W g
  ext x
  apply (frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)).injective
  change frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)
    (localFrameSheafPointEquiv P rank E f a W.unop
      ((relativePoints V (localFrameRepresentingSpace P rank E f)).val.map g x)) =
    frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)
      ((frameSheaf P rank E).val.map ((Over.map f).map g.unop).op
        (localFrameSheafPointEquiv P rank E f a U.unop x))
  simp only [localFrameSheafPointEquiv, Equiv.trans_apply]
  rw [frameSheafPointsEquiv_natural_over]
  refine ((frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)).apply_symm_apply _).trans ?_
  have hn := hnatural g.unop
    (relativePointsEquiv V U.unop (localFrameRepresentingSpace P rank E f) x)
  change localFramePointEquiv P rank E f a W.unop
    (g.unop ≫ relativePointsEquiv V U.unop (localFrameRepresentingSpace P rank E f) x) = _
  refine hn.trans ?_
  exact congrArg (fun q => fun s =>
    pullFrames P rank E ((Over.map f).obj U.unop).hom g.unop.left q s ≪≫
      (Scheme.Modules.pullbackCongr (Over.w ((Over.map f).map g.unop))).app (E.obj.carrier s))
    ((frameSheafPointsEquiv P rank E ((Over.map f).obj U.unop)).apply_symm_apply _).symm

/-- The verified natural local GL-point equivalence is the actual
representing isomorphism on the whole relative Zariski site. -/
def localFrameSheafIso [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) :
    relativePoints V (localFrameRepresentingSpace P rank E f) ≅
      (Scheme.zariskiTopology.overMapPullback (Type u) f).obj (frameSheaf P rank E) :=
  localFrameSheafIsoOfNaturality P rank E f a
    (localFramePointEquiv_natural_over P rank E f a)

/-- The actual frame sheaf is represented by the scheme glued from its
native general-linear local charts along the simultaneous frame cover. -/
def frameSheafRepresentation [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    RelativeRepresentation (frameSheaf P rank E) :=
  RelativeRepresentation.ofOpenCover (frameSheaf P rank E) (frameTrivializingCover P rank E)
    (fun x =>
      { space := localFrameRepresentingSpace P rank E (frameTrivializingOpen P rank E x).ι
        points := localFrameSheafIso P rank E (frameTrivializingOpen P rank E x).ι
          (frameTrivialization P rank E x) })

/-- A chosen actual carrier frame identifies the pulled-back representing
scheme with the native iterated general linear scheme over that chart. -/
def frameRepresentationChartIso [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) :
    schemeOverBaseChange (frameSheafRepresentation P rank E).space f ≅
      localFrameRepresentingSpace P rank E f :=
  ((frameSheafRepresentation P rank E).baseChange f).readIso
    (⟨localFrameRepresentingSpace P rank E f, localFrameSheafIso P rank E f a⟩ :
      RelativeRepresentation ((Scheme.zariskiTopology.overMapPullback (Type u) f).obj
        (frameSheaf P rank E)))
    (Iso.refl _)

/-- The actual chart isomorphism induces exactly the two representing
isomorphisms on relative point sheaves; this fixes its equivariant meaning. -/
theorem frameRepresentationChartIso_points [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) :
    relativePointsMap (frameRepresentationChartIso P rank E f a).hom =
      ((frameSheafRepresentation P rank E).baseChange f).points.hom ≫
        (localFrameSheafIso P rank E f a).inv := by
  change relativePointsMap (((frameSheafRepresentation P rank E).baseChange f).readMap
    (⟨localFrameRepresentingSpace P rank E f, localFrameSheafIso P rank E f a⟩ :
      RelativeRepresentation ((Scheme.zariskiTopology.overMapPullback (Type u) f).obj
        (frameSheaf P rank E))) (𝟙 _)) = _
  rw [RelativeRepresentation.readMap_points]
  simp only [Category.id_comp]

/-- On every actual test morphism, the chart isomorphism preserves its
original carrier frame. This is the pointwise input for equivariance. -/
theorem frameRepresentationChartIso_frames [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f)
    (U : Over V)
    (x : U ⟶ schemeOverBaseChange (frameSheafRepresentation P rank E).space f) :
    localFramePointEquiv P rank E f a U (x ≫ (frameRepresentationChartIso P rank E f a).hom) =
      frameSheafPointsEquiv P rank E ((Over.map f).obj U)
        (((frameSheafRepresentation P rank E).baseChange f).points.hom.val.app (op U)
          ((relativePointsEquiv V U
            (schemeOverBaseChange (frameSheafRepresentation P rank E).space f)).symm x)) := by
  let p := (relativePointsEquiv V U
    (schemeOverBaseChange (frameSheafRepresentation P rank E).space f)).symm x
  have he : relativePointsMap (frameRepresentationChartIso P rank E f a).hom ≫
      (localFrameSheafIso P rank E f a).hom =
        ((frameSheafRepresentation P rank E).baseChange f).points.hom := by
    rw [frameRepresentationChartIso_points, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hp := congrArg (fun q :
    relativePoints V (schemeOverBaseChange (frameSheafRepresentation P rank E).space f) ⟶
      (Scheme.zariskiTopology.overMapPullback (Type u) f).obj (frameSheaf P rank E) =>
        q.val.app (op U) p) he
  have hpp := congrArg (frameSheafPointsEquiv P rank E ((Over.map f).obj U)) hp
  change frameSheafPointsEquiv P rank E ((Over.map f).obj U)
    ((frameSheafPointsEquiv P rank E ((Over.map f).obj U)).symm
      (localFramePointEquiv P rank E f a U
        (relativePointsEquiv V U (localFrameRepresentingSpace P rank E f)
          ((relativePointsMap (frameRepresentationChartIso P rank E f a).hom).val.app (op U) p)))) = _ at hpp
  have hc := (frameSheafPointsEquiv P rank E ((Over.map f).obj U)).apply_symm_apply
    (localFramePointEquiv P rank E f a U
      (relativePointsEquiv V U (localFrameRepresentingSpace P rank E f)
        ((relativePointsMap (frameRepresentationChartIso P rank E f a).hom).val.app (op U) p)))
  have h := hc.symm.trans hpp
  rw [relativePointsMap_app, Equiv.apply_symm_apply] at h
  exact h

end
end SHIGURE.RealizationFamilies.Quotient
