import Formal.SHIGURE.Part2.Quotient.FrameLocalCharts
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence
import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentZariskiStack
import Formal.SHIGURE.Part2.Schemes.CoreDescent
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Types.Products

/-! # The relative sheaf of actual carrier frames

The core of the quasi-coherent module stack supplies the isomorphism
sheaf. Its finite named free source is compared with the actual free
sheaf after arbitrary pullback; taking the product retains all sorts.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open SchemeDescent

noncomputable section
universe u

private abbrev Q := quasiCoherentModulesPseudofunctor.{u}
private abbrev C := corePseudofunctor Q

private instance qcZariskiStack : Q.IsStack Scheme.zariskiTopology :=
  quasiCoherentModules_isZariskiStack

private instance coreQcZariskiStack : C.IsStack Scheme.zariskiTopology :=
  corePseudofunctor_isStack Q Scheme.zariskiTopology

/-- The actual rank-n finite free sheaf, as an object of quasi-coherent modules. -/
private def freeQuasiCoherent (T : Scheme.{u}) (n : ℕ) : Q.obj (.mk (op T)) :=
  ⟨Marked.freeModuleSheaf T n, freeModuleSheaf_quasiCoherent T n⟩

/-- The core's morphisms retain exactly the actual carrier isomorphisms. -/
private def coreModuleIsoEquiv {T : Scheme.{u}} (M N : Q.obj (.mk (op T))) :
    (Core.mk M ⟶ Core.mk N) ≃ (M.obj ≅ N.obj) where
  toFun a := (quasiCoherentModulesProperty.prop (.mk (op T))).ι.mapIso a.iso
  invFun e := ⟨ObjectProperty.isoMk (quasiCoherentModulesProperty.prop (.mk (op T))) e⟩
  left_inv a := by cases a; rfl
  right_inv e := by cases e; rfl

/-- The ordinary isomorphism sheaf of a fixed free source and carrier. -/
private def carrierFrameHomSheaf {T : Scheme.{u}} (M : Q.obj (.mk (op T))) (n : ℕ) :
    Sheaf (Scheme.zariskiTopology.over T) (Type u) :=
  C.sheafHom Scheme.zariskiTopology (Core.mk (freeQuasiCoherent T n)) (Core.mk M)

/-- Each value of the core Hom sheaf is an actual frame on the test scheme. -/
private def carrierFrameHomEquiv {T : Scheme.{u}} (M : Q.obj (.mk (op T))) (n : ℕ)
    (U : Over T) :
    (carrierFrameHomSheaf M n).val.obj (op U) ≃
      (Marked.freeModuleSheaf U.left n ≅ (Scheme.Modules.pullback U.hom).obj M.obj) :=
  (coreModuleIsoEquiv
    ((Q.map U.hom.op.toLoc).toFunctor.obj (freeQuasiCoherent T n))
    ((Q.map U.hom.op.toLoc).toFunctor.obj M)).trans
    { toFun := fun a => (freeModuleSheafPullbackIso U.hom n).symm ≪≫ a
      invFun := fun a => freeModuleSheafPullbackIso U.hom n ≪≫ a
      left_inv a := Iso.ext (by simp)
      right_inv a := Iso.ext (by simp) }

/-- The free source comparison cancels the inverse module composition
constraint in the core Hom sheaf's restriction. -/
private theorem freePullback_inv_comp_inv {T U V : Scheme.{u}}
    (f : U ⟶ T) (g : V ⟶ U) (n : ℕ) :
    (freeModuleSheafPullbackIso (g ≫ f) n).inv ≫
      (Scheme.Modules.pullbackComp g f).inv.app (Marked.freeModuleSheaf T n) =
    (freeModuleSheafPullbackIso g n).inv ≫
      (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f n).inv := by
  rw [← freeModuleSheafPullbackIso_inv_comp f g n]
  change (freeModuleSheafPullbackIso g n).inv ≫
    (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f n).inv ≫
    (Scheme.Modules.pullbackComp g f).hom.app (Marked.freeModuleSheaf T n) ≫
    (Scheme.Modules.pullbackComp g f).inv.app (Marked.freeModuleSheaf T n) = _
  rw [Iso.hom_inv_id_app]
  exact congrArg ((freeModuleSheafPullbackIso g n).inv ≫ ·)
    (Category.comp_id ((Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f n).inv))

/-- The actual frame comparison respects every raw test-scheme pullback. -/
private theorem carrierFrameHomEquiv_natural {T U V : Scheme.{u}}
    (M : Q.obj (.mk (op T))) (n : ℕ) (f : U ⟶ T) (g : V ⟶ U)
    (a : (carrierFrameHomSheaf M n).val.obj (op (Over.mk f))) :
    carrierFrameHomEquiv M n (Over.mk (g ≫ f))
      ((carrierFrameHomSheaf M n).val.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op a) =
    (freeModuleSheafPullbackIso g n).symm ≪≫
      (Scheme.Modules.pullback g).mapIso (carrierFrameHomEquiv M n (Over.mk f) a) ≪≫
      (Scheme.Modules.pullbackComp g f).app M.obj := by
  apply Iso.ext
  change (freeModuleSheafPullbackIso (g ≫ f) n).inv ≫
      (Scheme.Modules.pullbackComp g f).inv.app (Marked.freeModuleSheaf T n) ≫
      (Scheme.Modules.pullback g).map ((coreModuleIsoEquiv _ _) a).hom ≫
      (Scheme.Modules.pullbackComp g f).hom.app M.obj = _
  rw [← Category.assoc, freePullback_inv_comp_inv]
  change (freeModuleSheafPullbackIso g n).inv ≫
    (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f n).inv ≫
    (Scheme.Modules.pullback g).map ((coreModuleIsoEquiv _ _) a).hom ≫
    (Scheme.Modules.pullbackComp g f).hom.app M.obj =
    (freeModuleSheafPullbackIso g n).inv ≫
    (Scheme.Modules.pullback g).map
      ((freeModuleSheafPullbackIso f n).inv ≫ ((coreModuleIsoEquiv _ _) a).hom) ≫
    (Scheme.Modules.pullbackComp g f).hom.app M.obj
  rw [Functor.map_comp, Category.assoc]

/-- A commuting test triangle preserves the same carrier-frame pullback,
with its actual structural-map equality retained as a pullback comparison. -/
private theorem carrierFrameHomEquiv_natural_target {T U V : Scheme.{u}}
    (M : Q.obj (.mk (op T))) (n : ℕ) (f : U ⟶ T) (g : V ⟶ U) (h : V ⟶ T)
    (hw : g ≫ f = h) (a : (carrierFrameHomSheaf M n).val.obj (op (Over.mk f))) :
    carrierFrameHomEquiv M n (Over.mk h)
      ((carrierFrameHomSheaf M n).val.map (Over.homMk g hw : Over.mk h ⟶ Over.mk f).op a) =
    (freeModuleSheafPullbackIso g n).symm ≪≫
      (Scheme.Modules.pullback g).mapIso (carrierFrameHomEquiv M n (Over.mk f) a) ≪≫
      (Scheme.Modules.pullbackComp g f).app M.obj ≪≫
      (Scheme.Modules.pullbackCongr hw).app M.obj := by
  subst h
  simpa only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.trans_refl] using
    carrierFrameHomEquiv_natural M n f g a

/-- The carrier-frame Hom comparison is natural for every slice morphism. -/
private theorem carrierFrameHomEquiv_natural_over {T : Scheme.{u}}
    (M : Q.obj (.mk (op T))) (n : ℕ) {U V : Over T} (f : V ⟶ U)
    (a : (carrierFrameHomSheaf M n).val.obj (op U)) :
    carrierFrameHomEquiv M n V ((carrierFrameHomSheaf M n).val.map f.op a) =
    (freeModuleSheafPullbackIso f.left n).symm ≪≫
      (Scheme.Modules.pullback f.left).mapIso (carrierFrameHomEquiv M n U a) ≪≫
      (Scheme.Modules.pullbackComp f.left U.hom).app M.obj ≪≫
      (Scheme.Modules.pullbackCongr (Over.w f)).app M.obj :=
  carrierFrameHomEquiv_natural_target M n U.hom f.left V.hom (Over.w f) a

/-- Evaluation of an actual sheaf product is the product of its values. -/
private def sheafProductPointEquiv {D : Type*} [Category D] (J : GrothendieckTopology D)
    {I : Type u} (F : I → Sheaf J (Type u)) (U : Dᵒᵖ) :
    (∏ᶜ F).val.obj U ≃ ∀ i, (F i).val.obj U := by
  let E := sheafToPresheaf J (Type u) ⋙ (evaluation Dᵒᵖ (Type u)).obj U
  exact ((isLimitOfHasProductOfPreservesLimit E F).conePointUniqueUpToIso
    (Types.productLimitCone (fun i => (F i).val.obj U)).isLimit).toEquiv

/-- The product evaluation comparison reads the actual product projection. -/
private theorem sheafProductPointEquiv_apply {D : Type*} [Category D]
    (J : GrothendieckTopology D) {I : Type u} (F : I → Sheaf J (Type u))
    (U : Dᵒᵖ) (a : (∏ᶜ F).val.obj U) (i : I) :
    sheafProductPointEquiv J F U a i = (Pi.π F i).val.app U a := by
  let E := sheafToPresheaf J (Type u) ⋙ (evaluation Dᵒᵖ (Type u)).obj U
  exact congr_fun (IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitOfHasProductOfPreservesLimit E F)
    (Types.productLimitCone (fun i => (F i).val.obj U)).isLimit ⟨i⟩) a

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The carrier Hom sheaf attached to one original realization sort. -/
private def frameFactorSheaf {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (s : sig.SortType) :
    Sheaf (Scheme.zariskiTopology.over T) (Type u) :=
  carrierFrameHomSheaf
    (⟨E.obj.carrier s, (E.property.1 s).1.quasiCoherent⟩ : Q.obj (.mk (op T))) (rank s)

/-- The relative Zariski sheaf of carrier frames, with every sort retained. -/
def frameSheaf {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Sheaf (Scheme.zariskiTopology.over T) (Type u) :=
  ∏ᶜ frameFactorSheaf P rank E

/-- Test sections of the frame sheaf are the original actual carrier frames. -/
def frameSheafPointsEquiv {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Over T) :
    (frameSheaf P rank E).val.obj (op U) ≃ Frames P rank E U.hom :=
  (sheafProductPointEquiv _ _ (op U)).trans
    (Equiv.piCongrRight fun s => carrierFrameHomEquiv _ (rank s) U)

/-- A frame-sheaf point reads its actual carrier isomorphism in every sort. -/
private theorem frameSheafPointsEquiv_apply {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (U : Over T) (a : (frameSheaf P rank E).val.obj (op U)) (s : sig.SortType) :
    frameSheafPointsEquiv P rank E U a s =
      carrierFrameHomEquiv
        (⟨E.obj.carrier s, (E.property.1 s).1.quasiCoherent⟩ : Q.obj (.mk (op T))) (rank s) U
        ((Pi.π (frameFactorSheaf P rank E) s).val.app (op U) a) := by
  change carrierFrameHomEquiv _ _ U
    (sheafProductPointEquiv _ _ (op U) a s) = _
  rw [sheafProductPointEquiv_apply]

/-- Frame-sheaf restriction is the existing pullback of actual carrier
frames, including the canonical finite free source comparison. -/
theorem frameSheafPointsEquiv_natural {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U)
    (a : (frameSheaf P rank E).val.obj (op (Over.mk f))) :
    frameSheafPointsEquiv P rank E (Over.mk (g ≫ f))
      ((frameSheaf P rank E).val.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op a) =
      pullFrames P rank E f g (frameSheafPointsEquiv P rank E (Over.mk f) a) := by
  funext s
  rw [frameSheafPointsEquiv_apply]
  have hp := congr_fun ((Pi.π (frameFactorSheaf P rank E) s).val.naturality
    (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op) a
  change (Pi.π (frameFactorSheaf P rank E) s).val.app (op (Over.mk (g ≫ f)))
      ((frameSheaf P rank E).val.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op a) =
    (frameFactorSheaf P rank E s).val.map (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f).op
      ((Pi.π (frameFactorSheaf P rank E) s).val.app (op (Over.mk f)) a) at hp
  rw [hp]
  refine (carrierFrameHomEquiv_natural
    (⟨E.obj.carrier s, (E.property.1 s).1.quasiCoherent⟩ : Q.obj (.mk (op T)))
    (rank s) f g ((Pi.π (frameFactorSheaf P rank E) s).val.app (op (Over.mk f)) a)).trans ?_
  change (freeModuleSheafPullbackIso g (rank s)).symm ≪≫
    (Scheme.Modules.pullback g).mapIso
      (carrierFrameHomEquiv _ _ (Over.mk f)
        ((Pi.π (frameFactorSheaf P rank E) s).val.app (op (Over.mk f)) a)) ≪≫
    (Scheme.Modules.pullbackComp g f).app (E.obj.carrier s) = _
  rw [← frameSheafPointsEquiv_apply]
  rfl

/-- Frame-sheaf points are natural for all morphisms in the slice, retaining
the structural-map equality of the morphism as its canonical comparison. -/
theorem frameSheafPointsEquiv_natural_over {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    {U V : Over T} (f : V ⟶ U) (a : (frameSheaf P rank E).val.obj (op U)) :
    frameSheafPointsEquiv P rank E V ((frameSheaf P rank E).val.map f.op a) =
      fun s => pullFrames P rank E U.hom f.left (frameSheafPointsEquiv P rank E U a) s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s) := by
  funext s
  rw [frameSheafPointsEquiv_apply]
  have hp := congr_fun ((Pi.π (frameFactorSheaf P rank E) s).val.naturality f.op) a
  change (Pi.π (frameFactorSheaf P rank E) s).val.app (op V)
      ((frameSheaf P rank E).val.map f.op a) =
    (frameFactorSheaf P rank E s).val.map f.op
      ((Pi.π (frameFactorSheaf P rank E) s).val.app (op U) a) at hp
  rw [hp]
  refine (carrierFrameHomEquiv_natural_over
    (⟨E.obj.carrier s, (E.property.1 s).1.quasiCoherent⟩ : Q.obj (.mk (op T)))
    (rank s) f ((Pi.π (frameFactorSheaf P rank E) s).val.app (op U) a)).trans ?_
  change (freeModuleSheafPullbackIso f.left (rank s)).symm ≪≫
    (Scheme.Modules.pullback f.left).mapIso
      (carrierFrameHomEquiv _ _ U
        ((Pi.π (frameFactorSheaf P rank E) s).val.app (op U) a)) ≪≫
    (Scheme.Modules.pullbackComp f.left U.hom).app (E.obj.carrier s) ≪≫
    (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s) = _
  rw [← frameSheafPointsEquiv_apply]
  rfl

end
end SHIGURE.RealizationFamilies.Quotient
