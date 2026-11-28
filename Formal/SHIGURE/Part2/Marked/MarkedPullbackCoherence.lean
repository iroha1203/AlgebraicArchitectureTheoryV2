import Formal.SHIGURE.Part2.Marked.MarkedRealizations
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections

/-! # Coherence of actual marked scheme pullback

The free-source comparisons are the canonical pullback comparisons of
mathlib. Their unit and composition identities lift the actual realization
comparisons to marked realizations and hence to their isomorphism classes.
Base-map congruence is explicit, so the resulting identities apply to the
fixed-base fibers used by the marked representing scheme.
-/

universe u

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
variable {X Y Z : Scheme.{u}}

/-- The canonical unit-sheaf comparison is the mate of the actual map of structure sheaves. -/
private theorem freeUnitPullback_homEquiv (f : Y ⟶ X) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit f.toRingCatSheafHom

/-- The unit comparison agrees with the actual pullback identity constraint. -/
private theorem freeUnitPullback_id (X : Scheme.{u}) :
    SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom (𝟙 X)) =
      (Scheme.Modules.pullbackId X).hom.app (SheafOfModules.unit X.ringCatSheaf) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [pullbackId_homEquiv, freeUnitPullback_homEquiv]
  ext U x
  rfl

/-- The canonical inverse composition comparison transports the actual adjunction mate. -/
private theorem pullbackComp_inv_homEquiv (f : Y ⟶ X) (g : Z ⟶ Y)
    (M : X.Modules) (N : Z.Modules)
    (q : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M) ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _
      ((Scheme.Modules.pullbackComp g f).inv.app M ≫ q) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g)).homEquiv _ _ q ≫
        (Scheme.Modules.pushforwardComp g f).hom.app N := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    pullbackComp_inv_unit]
  rw [Adjunction.homEquiv_unit]
  simp only [Category.assoc]
  rw [← (Scheme.Modules.pushforwardComp g f).hom.naturality]

/-- Pulling back the unit sheaf twice agrees with its direct canonical comparison. -/
theorem freeUnitPullback_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    (Scheme.Modules.pullback g).map (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) ≫
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom =
    (Scheme.Modules.pullbackComp g f).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
      SheafOfModules.pullbackObjUnitToUnit (g ≫ f).toRingCatSheafHom := by
  apply (cancel_epi ((Scheme.Modules.pullbackComp g f).inv.app _)).mp
  simp only [Iso.inv_hom_id_app_assoc]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _).injective
  rw [pullbackComp_inv_homEquiv, freeUnitPullback_homEquiv]
  rw [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ _) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left, freeUnitPullback_homEquiv,
    Adjunction.homEquiv_naturality_right, freeUnitPullback_homEquiv]
  ext U x
  rfl

/-- Inverse-image of opens is final because the whole source scheme supplies a terminal arrow. -/
private instance opensMapFinal (f : Y ⟶ X) : (TopologicalSpace.Opens.map f.base).Final :=
  ⟨fun U => by
    let T : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
      StructuredArrow.mk (homOfLE (show U ≤ f ⁻¹ᵁ (⊤ : X.Opens) from by simp))
    exact isConnected_of_isTerminal (StructuredArrow U (TopologicalSpace.Opens.map f.base)) (x := T)
      { lift := fun A => StructuredArrow.homMk (homOfLE le_top)
        uniq := fun A m _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }⟩

/-- The actual finite free pullback comparison retains the original named coproduct injections. -/
private theorem freeModuleSheafPullbackIso_ι (f : Y ⟶ X) (m : ℕ)
    (a : ULift.{u} (Fin m)) :
    (Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf) a) ≫
      (freeModuleSheafPullbackIso f m).hom =
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫ SheafOfModules.ιFree (R := Y.ringCatSheaf) a :=
  SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom a

/-- API for the actual finite free source: its identity pullback comparison
is the module-sheaf identity constraint, with no chosen normalization. -/
theorem freeModuleSheafPullbackIso_id (X : Scheme.{u}) (m : ℕ) :
    (freeModuleSheafPullbackIso (𝟙 X) m).hom =
      (Scheme.Modules.pullbackId X).hom.app
        (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) := by
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback (𝟙 X)) _ _
      (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{u} (Fin m))))
  intro a
  change (Scheme.Modules.pullback (𝟙 X)).map
    (SheafOfModules.ιFree (R := X.ringCatSheaf) (I := ULift.{u} (Fin m)) a) ≫ _ =
      (Scheme.Modules.pullback (𝟙 X)).map (SheafOfModules.ιFree (R := X.ringCatSheaf) a) ≫ _
  rw [freeModuleSheafPullbackIso_ι,
    freeUnitPullback_id, (Scheme.Modules.pullbackId X).hom.naturality]
  rfl

/-- API for the actual finite free source: successive canonical free
comparisons agree with the canonical module composition constraint. -/
theorem freeModuleSheafPullbackIso_comp (f : Y ⟶ X) (g : Z ⟶ Y) (m : ℕ) :
    (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f m).hom ≫
      (freeModuleSheafPullbackIso g m).hom =
    (Scheme.Modules.pullbackComp g f).hom.app
        (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ≫
      (freeModuleSheafPullbackIso (g ≫ f) m).hom := by
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback g) _ _
      (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback f) _ _
        (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{u} (Fin m)))))
  intro a
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
    (SheafOfModules.ιFree (R := X.ringCatSheaf) (I := ULift.{u} (Fin m)) a)) ≫ _ =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
        (SheafOfModules.ιFree (R := X.ringCatSheaf) a)) ≫ _
  rw [← Category.assoc, ← Functor.map_comp]
  rw [freeModuleSheafPullbackIso_ι,
    Functor.map_comp, Category.assoc,
    freeModuleSheafPullbackIso_ι,
    ← Category.assoc, freeUnitPullback_comp]
  rw [Category.assoc]
  have natural := (Scheme.Modules.pullbackComp g f).hom.naturality
    (SheafOfModules.ιFree (R := X.ringCatSheaf) a)
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
    (SheafOfModules.ιFree (R := X.ringCatSheaf) a)) ≫ _ = _ at natural
  rw [← Category.assoc _ _ (freeModuleSheafPullbackIso (g ≫ f) m).hom, natural,
    Category.assoc, freeModuleSheafPullbackIso_ι]

/-- Inverse-source form of the canonical finite free composition identity;
this is the form used by actual markings, whose source comparison is inverse. -/
theorem freeModuleSheafPullbackIso_inv_comp (f : Y ⟶ X) (g : Z ⟶ Y) (m : ℕ) :
    (freeModuleSheafPullbackIso g m).inv ≫
      (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f m).inv ≫
        (Scheme.Modules.pullbackComp g f).hom.app
          (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) =
    (freeModuleSheafPullbackIso (g ≫ f) m).inv := by
  apply (cancel_mono (freeModuleSheafPullbackIso (g ≫ f) m).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id]
  rw [← freeModuleSheafPullbackIso_comp]
  rw [← Category.assoc ((Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f m).inv)]
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

end
end SHIGURE.SchemeDescent

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable {X Y Z : Scheme.{u}}

/-- Equality of coefficient base maps changes only the proof that the actual
primitive data satisfies its written Laws. This API retains every marking. -/
def schemeMarkedBaseCongrFunctor {b c : X ⟶ Spec (CommRingCat.of k)} (h : b = c) :
    SchemeMarkedRealization P generators rank b ⥤ SchemeMarkedRealization P generators rank c where
  obj A := ⟨{ realization := ⟨A.obj.realization.obj, h ▸ A.obj.realization.property⟩
              marking := A.obj.marking }, A.property⟩
  map m := ObjectProperty.homMk
    { realization := ObjectProperty.homMk m.hom.realization.hom
      preserves := m.hom.preserves }
  map_id _ := (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _
  map_comp _ _ := (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _

/-- Canonical equivalence between fixed-base marked fibers for equal scheme
maps. Implementation notes: only Law proofs are transported, leaving the
actual sheaves, primitive maps, and named generators definitionally unchanged. -/
def schemeMarkedBaseCongr {b c : X ⟶ Spec (CommRingCat.of k)} (h : b = c) :
    SchemeMarkedRealization P generators rank b ≌ SchemeMarkedRealization P generators rank c where
  functor := schemeMarkedBaseCongrFunctor P generators rank h
  inverse := schemeMarkedBaseCongrFunctor P generators rank h.symm
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _)

/-- Equality transport on the small isomorphism-class sets. The identity
transport is the identity map, which is the simp orientation of this API. -/
def markBaseCongr {b c : X ⟶ Spec (CommRingCat.of k)} (h : b = c) :
    Mark P generators rank b ≃ Mark P generators rank c := by
  subst c
  exact Equiv.refl _

/-- A marking-preserving primitive isomorphism lifts to the actual marked
category. This auxiliary constructor is used with canonical pullback isos. -/
def schemeMarkedIsoMk {b : X ⟶ Spec (CommRingCat.of k)}
    (A B : SchemeMarkedRealization P generators rank b)
    (e : A.obj.realization.obj ≅ B.obj.realization.obj)
    (preserves : ∀ s, A.obj.marking s ≫ e.hom.onSort s = B.obj.marking s) : A ≅ B where
  hom := ObjectProperty.homMk
    { realization := ObjectProperty.homMk e.hom
      preserves := preserves }
  inv := ObjectProperty.homMk
    { realization := ObjectProperty.homMk e.inv
      preserves := fun s => by
        change B.obj.marking s ≫ e.inv.onSort s = A.obj.marking s
        rw [← preserves s, Category.assoc]
        have hi : e.hom.onSort s ≫ e.inv.onSort s = 𝟙 _ :=
          congrArg (fun m => m.onSort s) e.hom_inv_id
        rw [hi, Category.comp_id] }
  hom_inv_id := (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _
  inv_hom_id := (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _

/-- The actual marked pullback identity comparison; the fixed-base fiber
is transported by the ordinary category identity equality. -/
def schemeMarkedPullbackId (b : X ⟶ Spec (CommRingCat.of k)) :
    schemeMarkedPullback P generators rank (𝟙 X) b ⋙
      (schemeMarkedBaseCongr P generators rank (Category.id_comp b)).functor ≅
    𝟭 (SchemeMarkedRealization P generators rank b) := by
  refine NatIso.ofComponents (fun A => schemeMarkedIsoMk P generators rank _ A
    ((ObjectProperty.ι (fun C : SchemeTensorStructure X sig =>
      ∀ s, IsQuasiCoherentModule (C.carrier s))).mapIso
        ((schemeStructurePullbackId X).app
          ((schemeRealizationToQuasiCoherent P rank b).obj A.obj.realization))) ?_)
    (fun m => (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _)
  intro s
  change ((SchemeDescent.freeModuleSheafPullbackIso (𝟙 X) (generators s)).inv ≫
    (Scheme.Modules.pullback (𝟙 X)).map (A.obj.marking s)) ≫
      (Scheme.Modules.pullbackId X).hom.app _ = A.obj.marking s
  rw [Category.assoc, (Scheme.Modules.pullbackId X).hom.naturality,
    ← Category.assoc, ← freeModuleSheafPullbackIso_id]
  simp only [Iso.inv_hom_id, Category.id_comp, Functor.id_map]

/-- The actual marked pullback composition comparison; its source includes
the associativity equality of the map to the coefficient spectrum. -/
def schemeMarkedPullbackComp (f : Y ⟶ X) (g : Z ⟶ Y)
    (b : X ⟶ Spec (CommRingCat.of k)) :
    (schemeMarkedPullback P generators rank f b ⋙
      schemeMarkedPullback P generators rank g (f ≫ b)) ⋙
        (schemeMarkedBaseCongr P generators rank (Category.assoc g f b).symm).functor ≅
    schemeMarkedPullback P generators rank (g ≫ f) b := by
  refine NatIso.ofComponents (fun A => schemeMarkedIsoMk P generators rank _ _
    ((ObjectProperty.ι (fun C : SchemeTensorStructure Z sig =>
      ∀ s, IsQuasiCoherentModule (C.carrier s))).mapIso
        ((schemeStructurePullbackComp f g).app
          ((schemeRealizationToQuasiCoherent P rank b).obj A.obj.realization))) ?_)
    (fun m => (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _)
  intro s
  change ((SchemeDescent.freeModuleSheafPullbackIso g (generators s)).inv ≫
    (Scheme.Modules.pullback g).map
      ((SchemeDescent.freeModuleSheafPullbackIso f (generators s)).inv ≫
        (Scheme.Modules.pullback f).map (A.obj.marking s))) ≫
      (Scheme.Modules.pullbackComp g f).hom.app _ =
    (SchemeDescent.freeModuleSheafPullbackIso (g ≫ f) (generators s)).inv ≫
      (Scheme.Modules.pullback (g ≫ f)).map (A.obj.marking s)
  rw [Functor.map_comp]
  simp only [Category.assoc]
  have natural := (Scheme.Modules.pullbackComp g f).hom.naturality (A.obj.marking s)
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (A.obj.marking s)) ≫ _ = _ at natural
  rw [natural]
  rw [← Category.assoc, ← Category.assoc,
    Category.assoc (SchemeDescent.freeModuleSheafPullbackIso g (generators s)).inv]
  exact congrArg (fun q => q ≫ (Scheme.Modules.pullback (g ≫ f)).map (A.obj.marking s))
    (freeModuleSheafPullbackIso_inv_comp f g (generators s))

/-- The marked identity comparison on every carrier is exactly the actual
module-sheaf identity comparison; markings introduce no changed normalization. -/
theorem schemeMarkedPullbackId_hom_onSort (b : X ⟶ Spec (CommRingCat.of k))
    (A : SchemeMarkedRealization P generators rank b) (s : sig.SortType) :
    ((schemeMarkedPullbackId P generators rank b).hom.app A).hom.realization.hom.onSort s =
      (Scheme.Modules.pullbackId X).hom.app (A.obj.realization.obj.carrier s) := rfl

/-- The marked composition comparison retains the actual module-sheaf
composition comparison on each carrier. -/
theorem schemeMarkedPullbackComp_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (b : X ⟶ Spec (CommRingCat.of k)) (A : SchemeMarkedRealization P generators rank b)
    (s : sig.SortType) :
    ((schemeMarkedPullbackComp P generators rank f g b).hom.app A).hom.realization.hom.onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.obj.realization.obj.carrier s) := rfl

/-- Identity equality transport is the identity on marked classes. -/
theorem markBaseCongr_refl (b : X ⟶ Spec (CommRingCat.of k))
    (x : Mark P generators rank b) : markBaseCongr P generators rank (rfl : b = b) x = x := rfl

/-- Successive base-map equality transports agree with the composite
transport, used when reassociating pullback and structure-map equalities. -/
theorem markBaseCongr_trans {a b c : X ⟶ Spec (CommRingCat.of k)}
    (h : a = b) (h' : b = c) (x : Mark P generators rank a) :
    markBaseCongr P generators rank h' (markBaseCongr P generators rank h x) =
      markBaseCongr P generators rank (h.trans h') x := by
  subst b
  subst c
  rfl

/-- Equality transport preserves the original marked class heterogeneously,
for APIs whose fixed-base source is identified by an `Over` morphism. -/
theorem markBaseCongr_heq {b c : X ⟶ Spec (CommRingCat.of k)} (h : b = c)
    (x : Mark P generators rank b) : HEq (markBaseCongr P generators rank h x) x := by
  subst c
  rfl

/-- The canonical base-map transport sends an original marked representative
to the class of the same representative in the equal-base fiber. -/
theorem markBaseCongr_mk {b c : X ⟶ Spec (CommRingCat.of k)} (h : b = c)
    (A : SchemeMarkedRealization P generators rank b) :
    markBaseCongr P generators rank h ((equivShrink _).toFun (Quotient.mk _ A)) =
      (equivShrink _).toFun (Quotient.mk _
        ((schemeMarkedBaseCongr P generators rank h).functor.obj A)) := by
  subst c
  rfl

/-- Pullback on small classes computes on the actual marked pullback of
every original representative. This core API requires no chart imports. -/
theorem markPullback_mk (f : Y ⟶ X) (b : X ⟶ Spec (CommRingCat.of k))
    (A : SchemeMarkedRealization P generators rank b) :
    markPullback P generators rank f b ((equivShrink _).toFun (Quotient.mk _ A)) =
      (equivShrink _).toFun (Quotient.mk _ ((schemeMarkedPullback P generators rank f b).obj A)) := by
  let F := schemeMarkedPullback P generators rank f b
  let qmap : Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)) →
      Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank (f ≫ b))) :=
    Quotient.map F.obj (fun _ _ h => ⟨F.mapIso h.some⟩)
  exact congrArg (fun q => (equivShrink _).toFun (qmap q))
    ((equivShrink _).left_inv (Quotient.mk _ A))

/-- The small marked-class action has the identity law, with the actual
identity equality of the coefficient base map made explicit. -/
theorem markPullback_id (b : X ⟶ Spec (CommRingCat.of k))
    (x : Mark P generators rank b) :
    markBaseCongr P generators rank (Category.id_comp b)
      (markPullback P generators rank (𝟙 X) b x) = x := by
  let q := (equivShrink
    (Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)))).symm x
  have hq : (equivShrink _).toFun q = x := (equivShrink _).apply_symm_apply x
  rw [← hq]
  induction q using Quotient.inductionOn with
  | h A =>
    rw [markPullback_mk, markBaseCongr_mk]
    exact congrArg (equivShrink _).toFun
      (Quotient.sound ⟨(schemeMarkedPullbackId P generators rank b).app A⟩)

/-- The small marked-class action respects composition. The association
change of the coefficient base map is induced by the actual marked iso. -/
theorem markPullback_comp (f : Y ⟶ X) (g : Z ⟶ Y)
    (b : X ⟶ Spec (CommRingCat.of k)) (x : Mark P generators rank b) :
    markBaseCongr P generators rank (Category.assoc g f b).symm
      (markPullback P generators rank g (f ≫ b) (markPullback P generators rank f b x)) =
    markPullback P generators rank (g ≫ f) b x := by
  let q := (equivShrink
    (Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)))).symm x
  have hq : (equivShrink _).toFun q = x := (equivShrink _).apply_symm_apply x
  rw [← hq]
  induction q using Quotient.inductionOn with
  | h A =>
    rw [markPullback_mk, markPullback_mk, markPullback_mk, markBaseCongr_mk]
    exact congrArg (equivShrink _).toFun
      (Quotient.sound ⟨(schemeMarkedPullbackComp P generators rank f g b).app A⟩)

/-- Equality transport of the coefficient map commutes with every actual
scheme pullback, supplying the reassociation API for representability. -/
theorem markPullback_baseCongr (f : Y ⟶ X)
    {b c : X ⟶ Spec (CommRingCat.of k)} (h : b = c) (x : Mark P generators rank b) :
    markPullback P generators rank f c (markBaseCongr P generators rank h x) =
      markBaseCongr P generators rank (congrArg (fun b => f ≫ b) h)
        (markPullback P generators rank f b x) := by
  subst c
  rfl

/-- Pullback along equal test-scheme maps agrees after transporting their
actual composite coefficient map. This is the map-congruence API. -/
theorem markPullback_congr {f g : Y ⟶ X} (h : f = g)
    (b : X ⟶ Spec (CommRingCat.of k)) (x : Mark P generators rank b) :
    markBaseCongr P generators rank (congrArg (fun f => f ≫ b) h)
      (markPullback P generators rank f b x) = markPullback P generators rank g b x := by
  subst g
  rfl

end
end SHIGURE.RealizationFamilies.Marked
