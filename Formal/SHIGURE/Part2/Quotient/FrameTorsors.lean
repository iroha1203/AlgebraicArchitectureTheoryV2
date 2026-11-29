import Formal.SHIGURE.Part2.Quotient.FrameNativeActions

/-! # The actual carrier-frame torsor

The original simultaneous free charts equivariantly trivialize the actual
representing frame scheme under its native frame-group action.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open CategoryTheory.MonoidalCategory
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The local chart isomorphism preserves the actual original frame
point after projection through the scheme fiber product. -/
theorem frameRepresentationChartIso_framePoint [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f)
    (U : Over V) (x : U ⟶ schemeOverBaseChange (frameScheme P rank E) f) :
    localFramePointEquiv P rank E f a U (x ≫ (frameRepresentationChartIso P rank E f a).hom) =
      framePointOverEquiv P rank E ((Over.map f).obj U)
        (schemeOverBaseChangePoints (frameScheme P rank E) f U x) := by
  let R := frameSheafRepresentation P rank E
  have h := frameRepresentationChartIso_frames P rank E f a U x
  have hp := Copying.RelativeRepresentation.pointEquiv_baseChange R f U x
  have ha := Copying.RelativeRepresentation.pointEquiv_apply (R.baseChange f) U x
  exact h.trans (congrArg (frameSheafPointsEquiv P rank E ((Over.map f).obj U))
    (ha.symm.trans hp))

/-- The two native pullbacks retain the group law on all local frame-chart matrices. -/
private def localFrameGroupPointsMulEquiv [Finite sig.SortType]
    {T V : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (f : V ⟶ T) (U : Over V) :
    (U ⟶ (groupBaseChange (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) ≃*
      ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U.left, ⊤) :=
  (groupBaseChangePointsMulEquiv _ f U).trans
    (frameGroupBaseChangePointsMulEquiv rank b (Over.mk (U.hom ≫ f)))

/-- Local frame-chart coordinates are the same original global coefficient
matrices obtained by projecting through the actual fiber product. -/
private theorem localFrameGroupPoints_projection [Finite sig.SortType]
    {T V : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (f : V ⟶ T) (U : Over V)
    (g : U ⟶ (groupBaseChange (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) :
    localFrameGroupPointsMulEquiv rank b f U g =
      frameGroupBaseChangePointsMulEquiv rank b ((Over.map f).obj U)
        (schemeOverBaseChangePoints
          (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X f U g) := by
  rfl

/-- A local chart sends its group element to the corresponding
precomposition of the original chart frame. -/
private theorem localFramePointEquiv_actFrames [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) (U : Over V)
    (x : U ⟶ (groupBaseChange
      (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) :
    localFramePointEquiv P rank E f a U x =
      actFrames P rank E (U.hom ≫ f) (pullFrames P rank E f U.hom a)
        (localFrameGroupPointsMulEquiv rank b f U x) := by
  apply (frameCoordinates P rank E (U.hom ≫ f) (pullFrames P rank E f U.hom a)).injective
  exact ((frameCoordinates P rank E (U.hom ≫ f)
    (pullFrames P rank E f U.hom a)).apply_symm_apply _).trans
    (frameCoordinates_actFrames P rank E (U.hom ≫ f) (pullFrames P rank E f U.hom a) _).symm

/-- The native regular action on a local group chart is precomposition
of the represented actual carrier frame by its original matrix family. -/
private theorem localFramePointEquiv_mul [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) (U : Over V)
    (x g : U ⟶ (groupBaseChange
      (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) :
    localFramePointEquiv P rank E f a U (CartesianMonoidalCategory.lift x g ≫ MonObj.mul) =
      actFrames P rank E ((Over.map f).obj U).hom
        (localFramePointEquiv P rank E f a U x)
        (frameGroupBaseChangePointsMulEquiv rank b ((Over.map f).obj U)
          (schemeOverBaseChangePoints
            (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X f U g)) := by
  rw [localFramePointEquiv_actFrames, localFramePointEquiv_actFrames]
  change actFrames P rank E (U.hom ≫ f) (pullFrames P rank E f U.hom a)
    (localFrameGroupPointsMulEquiv rank b f U (x * g)) = _
  rw [map_mul, actFrames_mul, localFrameGroupPoints_projection]
  simp only [Over.map_obj_hom]
  rw [localFrameGroupPoints_projection rank b f U g]

/-- Pointwise equivariance gives the native diagram by the universal
pair, with all actual schemes kept abstract in this categorical proof. -/
private theorem equivariant_of_points {S : Scheme.{u}} {G : Grp (Over S)}
    {X Y : Over S} (a : RightSchemeAction G X) (c : RightSchemeAction G Y) (i : X ≅ Y)
    (h : ∀ (U : Over S) (x : U ⟶ X) (g : U ⟶ G.X),
      CartesianMonoidalCategory.lift (x ≫ i.hom) g ≫ c.action =
        (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ i.hom) :
    (i.hom ⊗ₘ 𝟙 G.X) ≫ c.action = a.action ≫ i.hom := by
  have hp : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst X G.X ≫ i.hom)
      (CartesianMonoidalCategory.snd X G.X) = i.hom ⊗ₘ 𝟙 G.X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.tensorHom_fst]
    · simp only [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
  have ht := h (X ⊗ G.X) (CartesianMonoidalCategory.fst X G.X) (CartesianMonoidalCategory.snd X G.X)
  rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp, hp] at ht
  exact ht

/-- The original chosen carrier frame trivializes the actual frame
scheme equivariantly under the native right group action. -/
def frameChartEquivariantIso [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) :
    EquivariantIso ((frameAction P rank E).baseChange f)
      (regularAction (groupBaseChange
        (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f)) where
  iso := frameRepresentationChartIso P rank E f a
  equivariant := by
    let H := groupBaseChange (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f
    let X := schemeOverBaseChange (frameScheme P rank E) f
    let i : X ≅ H.X := frameRepresentationChartIso P rank E f a
    apply equivariant_of_points ((frameAction P rank E).baseChange f) (regularAction H) i
    intro U x g
    let q := CartesianMonoidalCategory.lift x g ≫ ((frameAction P rank E).baseChange f).action
    let xp := schemeOverBaseChangePoints (frameScheme P rank E) f U x
    let gp := schemeOverBaseChangePoints
      (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X f U g
    let m := frameGroupBaseChangePointsMulEquiv rank b ((Over.map f).obj U) gp
    have hb := (frameAction P rank E).baseChange_points f U x g
    have hp := frameAction_points P rank E ((Over.map f).obj U) xp gp
    have hread :
        framePointOverEquiv P rank E ((Over.map f).obj U)
          (schemeOverBaseChangePoints (frameScheme P rank E) f U q) =
        actFrames P rank E ((Over.map f).obj U).hom
          (framePointOverEquiv P rank E ((Over.map f).obj U) xp) m :=
      (congrArg (framePointOverEquiv P rank E ((Over.map f).obj U)) hb).trans
        ((congrArg (framePointOverEquiv P rank E ((Over.map f).obj U)) hp).trans
          (framePointAction_frames P rank E ((Over.map f).obj U) xp gp))
    have hx := frameRepresentationChartIso_framePoint P rank E f a U x
    have hq := frameRepresentationChartIso_framePoint P rank E f a U q
    have hl := localFramePointEquiv_mul P rank E f a U (x ≫ i.hom) g
    apply (localFramePointEquiv P rank E f a U).injective
    change localFramePointEquiv P rank E f a U
        (CartesianMonoidalCategory.lift (x ≫ i.hom) g ≫ (MonObj.mul : H.X ⊗ H.X ⟶ H.X)) =
      localFramePointEquiv P rank E f a U (q ≫ i.hom)
    exact hl.trans ((congrArg
      (fun z : Frames P rank E ((Over.map f).obj U).hom =>
        actFrames P rank E ((Over.map f).obj U).hom z m) hx).trans (hq.trans hread).symm)

/-- The frame scheme is the actual right frame-group torsor of Theorem
6.7; local free charts generate its fppf trivializations. -/
def frameTorsor [Finite sig.SortType] {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    RightTorsor (frameGroup (k := k) (sig := sig) rank) (Over.mk b) where
  total := frameScheme P rank E
  action := frameAction P rank E
  locallyTrivial := by
    let C := frameTrivializingCover P rank E
    let D : SchemeDescent.FppfCover.{u,u} T :=
      C.changeProp (Q := SchemeDescent.FppfComponent)
        (fun j => ⟨inferInstance, inferInstance⟩)
    refine ⟨D, fun j => ⟨?_⟩⟩
    exact frameChartEquivariantIso P rank E
      (frameTrivializingOpen P rank E j).ι (frameTrivialization P rank E j)

/-- The torsor construction retains the representing frame scheme,
rather than introducing an unrelated torsor carrier. -/
def frameTorsorSchemeIso [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (frameTorsor P rank E).total ≅ frameScheme P rank E := Iso.refl _

end

end SHIGURE.RealizationFamilies.Quotient
