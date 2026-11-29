import Formal.SHIGURE.Part2.Quotient.QuotientAlgebraDescent


/-! # Geometric gluing of actual quotient objects

Effective algebra descent supplies the actual affine total space.
The original functions coordinates supply its local scheme maps;
their overlap equations are the effective counit's equations.

## Implementation notes

The algebra counit is transported to all algebra sheaves by the
canonical inclusion strong transformation. Comparison calculations
therefore never unfold quasi-coherent full-subcategory comparisons.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u v


/-- The actual inclusion has identity naturality isomorphisms. -/
private def gluingAlgebraInclusion :
    Pseudofunctor.StrongTrans SchemeDescent.quasiCoherentSheafAlgebrasPseudofunctor
      SchemeDescent.sheafAlgebrasPseudofunctor := by
  letI : SchemeDescent.quasiCoherentSheafAlgebrasProperty.IsClosedUnderMapObj :=
    ⟨fun qc f => qc.pullback f.as.unop⟩
  exact SchemeDescent.quasiCoherentSheafAlgebrasProperty.ι


/-- Forgetting quasi-coherence retains every actual algebra. -/
private def gluingForgetAlgebraDatum
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) :
    SchemeDescent.sheafAlgebrasPseudofunctor.DescentData cover.f :=
  (SchemeDescent.strongTransDescentFunctor gluingAlgebraInclusion cover.f).obj D


/-- Inclusion changes no actual overlap algebra map. -/
private theorem gluingForgetAlgebraDatum_hom
    {T U : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover)
    (q : U ⟶ T) {i j : cover.I₀} (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (gluingForgetAlgebraDatum cover D).hom q p r hp hr = (D.hom q p r hp hr).hom := by
  change 𝟙 _ ≫ (D.hom q p r hp hr).hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]


/-- The actual effective counit transported to all algebra sheaves. -/
private def gluingForgetComparisonIso
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    {A : SchemeDescent.quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op T))}
    {D : SchemeDescent.FppfAlgebraDescentData cover}
    (e : (SchemeDescent.fppfAlgebraComparison cover).obj A ≅ D) :
    (SchemeDescent.sheafAlgebrasPseudofunctor.toDescentData cover.f).obj A.obj ≅
      gluingForgetAlgebraDatum cover D :=
  ((SchemeDescent.strongTransToDescentDataIso gluingAlgebraInclusion cover.f).app A).symm ≪≫
    (SchemeDescent.strongTransDescentFunctor gluingAlgebraInclusion cover.f).mapIso e


/-- Specialize the abstract comparison only after its proof is checked. -/
private def gluingAlgebraComparison
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) :
    (SchemeDescent.sheafAlgebrasPseudofunctor.toDescentData cover.f).obj
        (SchemeDescent.algebraDescendedObject cover D).obj ≅
      gluingForgetAlgebraDatum cover D :=
  gluingForgetComparisonIso cover (SchemeDescent.algebraDescendedComparisonIso cover D)


/-- The ordinary counit component is an actual algebra isomorphism. -/
private def gluingDescentEvaluation
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ T) (i : I) :
    F.DescentData f ⥤ F.obj (.mk (op (U i))) where
  obj D := D.obj i
  map e := e.hom i

/-- Comparison evaluation is constructed with an arbitrary
pseudofunctor and arbitrary comparison isomorphism. -/
private def gluingComparisonComponentIso
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ T)
    {A : F.obj (.mk (op T))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj A ≅ D) (i : I) :
    (F.map (f i).op.toLoc).toFunctor.obj A ≅ D.obj i :=
  (gluingDescentEvaluation F f i).mapIso e

/-- Evaluation retains the comparison's original hom component. -/
private theorem gluingComparisonComponentIso_hom
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ T)
    {A : F.obj (.mk (op T))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj A ≅ D) (i : I) :
    (gluingComparisonComponentIso F f e i).hom = e.hom.hom i := rfl

/-- The native component is annotated in the actual algebra
category before applying a further algebra pullback functor. -/
private def gluingSheafComponentIso
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    {A : Under T.sheaf} {D : SchemeDescent.sheafAlgebrasPseudofunctor.DescentData cover.f}
    (e : (SchemeDescent.sheafAlgebrasPseudofunctor.toDescentData cover.f).obj A ≅ D)
    (i : cover.I₀) : (SchemeDescent.pullbackAlgebra (cover.f i)).obj A ≅ D.obj i :=
  gluingComparisonComponentIso SchemeDescent.sheafAlgebrasPseudofunctor cover.f e i

/-- The annotated native component retains the original hom. -/
private theorem gluingSheafComponentIso_hom
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    {A : Under T.sheaf} {D : SchemeDescent.sheafAlgebrasPseudofunctor.DescentData cover.f}
    (e : (SchemeDescent.sheafAlgebrasPseudofunctor.toDescentData cover.f).obj A ≅ D)
    (i : cover.I₀) : (gluingSheafComponentIso cover e i).hom = e.hom.hom i := rfl

/-- Evaluate the already checked all-algebra comparison functorially. -/
private def gluingAlgebraCounit
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) (i : cover.I₀) :
    (SchemeDescent.pullbackAlgebra (cover.f i)).obj
        (SchemeDescent.algebraDescendedObject cover D).obj ≅ (D.obj i).obj :=
  gluingSheafComponentIso cover (gluingAlgebraComparison cover D) i


/-- The factorization of a base map determines the canonical algebra
pullback comparison, entirely in the all-algebra pseudofunctor. -/
private def gluingMapCatIsoApp {C : Type*} [Category C] {B E : Cat}
    {P Q : B ⟶ E} (e : P ≅ Q) (I : E ⥤ C) (M : B) :
    I.obj (P.toFunctor.obj M) ≅ I.obj (Q.toFunctor.obj M) := by
  let k := I.mapIso ((Cat.Hom.toNatIso e).app M)
  exact
    { hom := I.map (e.hom.toNatTrans.app M)
      inv := I.map (e.inv.toNatTrans.app M)
      hom_inv_id := k.hom_inv_id
      inv_hom_id := k.inv_hom_id }


/-- The generic comparison retains its original forward component. -/
private theorem gluingMapCatIsoApp_hom {C : Type*} [Category C] {B E : Cat}
    {P Q : B ⟶ E} (e : P ≅ Q) (I : E ⥤ C) (M : B) :
    (gluingMapCatIsoApp e I M).hom = I.map (e.hom.toNatTrans.app M) := rfl

/-- The generic comparison retains its original inverse component. -/
private theorem gluingMapCatIsoApp_inv {C : Type*} [Category C] {B E : Cat}
    {P Q : B ⟶ E} (e : P ≅ Q) (I : E ⥤ C) (M : B) :
    (gluingMapCatIsoApp e I M).inv = I.map (e.inv.toNatTrans.app M) := rfl


/-- A comparison's overlap equation is checked before specialization
to native algebra sheaves and their pullback comparisons. -/
private theorem gluingGenericComparison_comm
    {C : Type*} [Category C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    {T : C} {I : Type*} {U : I → C} {f : ∀ i, U i ⟶ T}
    {A : F.obj (.mk (op T))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj A ≅ D)
    {V : C} (q : V ⟶ T) {i j : I} (p : V ⟶ U i) (r : V ⟶ U j)
    (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    (F.map p.op.toLoc).toFunctor.map (e.hom.hom i) ≫ D.hom q p r hp hr =
      (((Cat.Hom.toNatIso (F.mapComp' (f i).op.toLoc p.op.toLoc q.op.toLoc
          (by simpa only [← Quiver.Hom.comp_toLoc, ← op_comp] using
            congrArg (fun z => z.op.toLoc) hp))).app A).inv ≫
        ((Cat.Hom.toNatIso (F.mapComp' (f j).op.toLoc r.op.toLoc q.op.toLoc
          (by simpa only [← Quiver.Hom.comp_toLoc, ← op_comp] using
            congrArg (fun z => z.op.toLoc) hr))).app A).hom) ≫
        (F.map r.op.toLoc).toFunctor.map (e.hom.hom j) :=
  e.hom.comm q p r hp hr


/-- Factor comparisons are constructed over an arbitrary
pseudofunctor before specializing to the actual algebra pullbacks. -/
private def gluingGenericFactorIso
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T U V : C} (A : F.obj (.mk (op T))) (a : U ⟶ T) (q : V ⟶ T)
    (p : V ⟶ U) (hp : p ≫ a = q) :
    (F.map q.op.toLoc).toFunctor.obj A ≅
      (F.map p.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj A) :=
  gluingMapCatIsoApp (F.mapComp' a.op.toLoc p.op.toLoc q.op.toLoc (by
    simpa only [← Quiver.Hom.comp_toLoc, ← op_comp] using
      congrArg (fun z => z.op.toLoc) hp)) (𝟭 _) A


/-- All projection normalization is done over arbitrary `F` and
arbitrary comparison data, before native sheaf values are supplied. -/
private theorem gluingGenericFactor_comm
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ T)
    {A : F.obj (.mk (op T))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj A ≅ D)
    {V : C} (q : V ⟶ T) {i j : I} (p : V ⟶ U i) (r : V ⟶ U j)
    (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    (F.map p.op.toLoc).toFunctor.map (gluingComparisonComponentIso F f e i).hom ≫
        D.hom q p r hp hr =
      ((gluingGenericFactorIso F A (f i) q p hp).inv ≫
        (gluingGenericFactorIso F A (f j) q r hr).hom) ≫
        (F.map r.op.toLoc).toFunctor.map (gluingComparisonComponentIso F f e j).hom := by
  rw [gluingComparisonComponentIso_hom, gluingComparisonComponentIso_hom]
  simpa only [gluingGenericFactorIso, gluingMapCatIsoApp_hom,
    gluingMapCatIsoApp_inv, CategoryTheory.Functor.id_map, Category.assoc] using
    gluingGenericComparison_comm e q p r hp hr


/-- A native factorization is interpreted through the generic
comparison API, so its proof data remain opaque to later calculations. -/
private def gluingAlgebraFactorIso
    {T U V : Scheme.{u}} (A : Under T.sheaf) (a : U ⟶ T) (q : V ⟶ T)
    (p : V ⟶ U) (hp : p ≫ a = q) :
    (SchemeDescent.pullbackAlgebra q).obj A ≅
      (SchemeDescent.pullbackAlgebra p).obj ((SchemeDescent.pullbackAlgebra a).obj A) :=
  gluingGenericFactorIso SchemeDescent.sheafAlgebrasPseudofunctor A a q p hp



/-- Postcomposing the original scheme maps commutes with functions
direct-image composition, with explicit slice types. -/
private theorem gluingDirectImage_naturality
    {Z U A B : Scheme.{u}} (c : U ⟶ Z) {a : A ⟶ U} {b : B ⟶ U}
    (e : Over.mk a ⟶ Over.mk b) :
    (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c b).inv ≫
        (SchemeDescent.pushforwardAlgebra c).map (SchemeDescent.directImageStructureMap e) =
      SchemeDescent.directImageStructureMap
          ((Over.map c).map e : Over.mk (a ≫ c) ⟶ Over.mk (b ≫ c)) ≫
        (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).inv := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext V
  change 𝟙 _ ≫ e.left.appLE _ _ _ = e.left.appLE _ _ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- An isomorphism of the actual pulled-back functions algebra makes
its normalized scheme lift an isomorphism of actual schemes. -/
private theorem gluing_isIso_pullbackLift
    {Z U R A : Scheme.{u}} (b : R ⟶ Z) (c : U ⟶ Z) (a : A ⟶ U)
    [IsAffineHom b] [IsAffineHom a] (h : A ⟶ R) (w : h ≫ b = a ≫ c)
    (e : (SchemeDescent.pullbackAlgebra c).obj (SchemeDescent.directImageStructure b) ≅
      SchemeDescent.directImageStructure a)
    (normal : (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _ e.hom =
      SchemeDescent.directImageStructureMap (Over.homMk h w : Over.mk (a ≫ c) ⟶ Over.mk b) ≫
        (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).inv) :
    IsIso (pullback.lift h a w) := by
  let down := pullback.snd b c
  let t : Over.mk a ⟶ Over.mk down := Over.homMk (pullback.lift h a w) (pullback.lift_snd _ _ _)
  let s : Over.mk (down ≫ c) ⟶ Over.mk b := Over.homMk (pullback.fst b c) pullback.condition
  let target := SchemeDescent.squareAlgebraIso (IsPullback.of_hasPullback b c)
  have geometric : (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _
      (target.hom ≫ SchemeDescent.directImageStructureMap t) =
        SchemeDescent.directImageStructureMap (Over.homMk h w : Over.mk (a ≫ c) ⟶ Over.mk b) ≫
          (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).inv := by
    rw [Adjunction.homEquiv_naturality_right, SchemeDescent.squareAlgebraIso_homEquiv]
    change (SchemeDescent.directImageStructureMap s ≫
      (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c down).inv) ≫
        (SchemeDescent.pushforwardAlgebra c).map (SchemeDescent.directImageStructureMap t) = _
    rw [Category.assoc, gluingDirectImage_naturality, ← Category.assoc,
      ← SchemeDescent.directImageStructureMap_comp]
    have eq : (Over.map c).map t ≫ s =
        (Over.homMk h w : Over.mk (a ≫ c) ⟶ Over.mk b) := by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    rw [eq]
  have he : target.hom ≫ SchemeDescent.directImageStructureMap t = e.hom :=
    ((SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _).injective (geometric.trans normal.symm)
  letI : IsAffineHom down := MorphismProperty.pullback_snd b c inferInstance
  let iso := SchemeDescent.QuasiCoherentAlgebra.affineIsoOfAlgebraIso down a (target.symm ≪≫ e)
  have hm : SchemeDescent.directImageStructureMap t = target.inv ≫ e.hom := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hi : iso.hom = t := by
    apply (SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv down a).injective
    rw [SchemeDescent.QuasiCoherentAlgebra.affineIsoOfAlgebraIso_hom,
      SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv_eq]
    exact hm.symm
  haveI : IsIso t := by rw [← hi]; infer_instance
  change IsIso ((Over.forget U).map t)
  infer_instance

/-- A normalized actual algebra pullback isomorphism constructs its
local map to the global relative spectrum by the affine universal property. -/
private def gluingLocalMap
    {T U A : Scheme.{u}} (C : SchemeDescent.QuasiCoherentAlgebra T)
    (B : Under T.sheaf) (global : C.algebraSheaf ≅ B)
    (c : U ⟶ T) (a : A ⟶ U)
    (e : (SchemeDescent.pullbackAlgebra c).obj B ≅ SchemeDescent.directImageStructure a) :
    Over.mk (a ≫ c) ⟶ Over.mk C.projection :=
  (SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv C.projection (a ≫ c)).symm
    (global.hom ≫ (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _ e.hom ≫
      (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).hom)

/-- The local map has exactly its original algebra-adjunction coordinate. -/
private theorem gluingLocalMap_coordinate
    {T U A : Scheme.{u}} (C : SchemeDescent.QuasiCoherentAlgebra T)
    (B : Under T.sheaf) (global : C.algebraSheaf ≅ B)
    (c : U ⟶ T) (a : A ⟶ U)
    (e : (SchemeDescent.pullbackAlgebra c).obj B ≅ SchemeDescent.directImageStructure a) :
    SchemeDescent.directImageStructureMap (gluingLocalMap C B global c a e) =
      global.hom ≫ (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _ e.hom ≫
        (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).hom := by
  rw [← SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv_eq]
  exact Equiv.apply_symm_apply _ _

/-- The local map is an actual pullback chart. The proof constructs
the inverse via the isomorphism of its actual functions algebra. -/
private theorem gluingLocalMap_isPullback
    {T U A : Scheme.{u}} (C : SchemeDescent.QuasiCoherentAlgebra T)
    (B : Under T.sheaf) (global : C.algebraSheaf ≅ B)
    (c : U ⟶ T) (a : A ⟶ U) [IsAffineHom a]
    (e : (SchemeDescent.pullbackAlgebra c).obj B ≅ SchemeDescent.directImageStructure a) :
    IsPullback (gluingLocalMap C B global c a e).left a C.projection c := by
  let m := gluingLocalMap C B global c a e
  have hl : IsIso (pullback.lift (f := C.projection) (g := c) m.left a m.w) :=
    gluing_isIso_pullbackLift C.projection c a m.left m.w
      ((SchemeDescent.pullbackAlgebra c).mapIso global ≪≫ e) (by
        change (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _
          ((SchemeDescent.pullbackAlgebra c).map global.hom ≫ e.hom) =
          SchemeDescent.directImageStructureMap m ≫
            (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).inv
        rw [Adjunction.homEquiv_naturality_left]
        have hc := gluingLocalMap_coordinate C B global c a e
        change SchemeDescent.directImageStructureMap m = _ at hc
        rw [hc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  exact IsPullback.of_iso_pullback ⟨m.w⟩
    (@asIso _ _ _ _ (pullback.lift (f := C.projection) (g := c) m.left a m.w) hl)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)


/-- The overlap equation is solved over independent algebra objects,
before substituting the concrete effective counit and its factors. -/
private theorem gluing_overlap_comparison
    {C : Type*} [Category C] {A B D E F K : C}
    (cp : A ≅ B) (cr : A ≅ D) (ip : B ⟶ E) (ir : D ⟶ F)
    (ep : E ≅ K) (er : F ≅ K)
    (comm : ip ≫ ep.hom ≫ er.inv = (cp.inv ≫ cr.hom) ≫ ir) :
    cp.hom ≫ ip ≫ ep.hom = cr.hom ≫ ir ≫ er.hom := by
  apply (cancel_mono er.inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [comm]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The actual affine pullback algebra isomorphism is annotated at
the pseudofunctor interface once, before overlap calculations. -/
private def gluingQuotientPullbackAlgebraIso
    {S U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action U)
    [IsAffineHom P.torsor.total.hom] (p : V ⟶ U) :
    (SchemeDescent.sheafAlgebrasPseudofunctor.map p.op.toLoc).toFunctor.obj
      (SchemeDescent.directImageStructure P.torsor.total.hom) ≅
        SchemeDescent.directImageStructure (P.baseChange p).torsor.total.hom :=
  quotientAlgebraPullbackIso P p


/-- Direct-image composition retains the actual forward functions map. -/
private theorem gluingDirectImage_hom_naturality
    {Z U A B : Scheme.{u}} (c : U ⟶ Z) {a : A ⟶ U} {b : B ⟶ U}
    (e : Over.mk a ⟶ Over.mk b) :
    (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c b).hom ≫
        SchemeDescent.directImageStructureMap
          ((Over.map c).map e : Over.mk (a ≫ c) ⟶ Over.mk (b ≫ c)) =
      (SchemeDescent.pushforwardAlgebra c).map (SchemeDescent.directImageStructureMap e) ≫
        (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).hom := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext V
  change 𝟙 _ ≫ e.left.appLE _ _ _ = e.left.appLE _ _ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Local relative-spectrum maps retain a compatible actual scheme map. -/
private theorem gluingLocalMap_naturality
    {T U A A' : Scheme.{u}} (C : SchemeDescent.QuasiCoherentAlgebra T)
    (B : Under T.sheaf) (global : C.algebraSheaf ≅ B)
    (c : U ⟶ T) (a : A ⟶ U) (a' : A' ⟶ U)
    (e : (SchemeDescent.pullbackAlgebra c).obj B ≅ SchemeDescent.directImageStructure a)
    (e' : (SchemeDescent.pullbackAlgebra c).obj B ≅ SchemeDescent.directImageStructure a')
    (t : Over.mk a ⟶ Over.mk a')
    (compatible : e'.hom ≫ SchemeDescent.directImageStructureMap t = e.hom) :
    (Over.map c).map t ≫ gluingLocalMap C B global c a' e' =
      gluingLocalMap C B global c a e := by
  apply (SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv C.projection (a ≫ c)).injective
  rw [SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv_eq,
    SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv_eq,
    SchemeDescent.directImageStructureMap_comp,
    gluingLocalMap_coordinate, gluingLocalMap_coordinate]
  simp only [Category.assoc]
  rw [gluingDirectImage_hom_naturality]
  have hn : (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _ e'.hom ≫
      (SchemeDescent.pushforwardAlgebra c).map (SchemeDescent.directImageStructureMap t) =
        (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _ e.hom := by
    rw [← Adjunction.homEquiv_naturality_right, compatible]
  simpa only [Category.assoc] using congrArg
    (fun z => global.hom ≫ z ≫
      (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).hom) hn

/-- The algebra composition comparison is normalized before the
actual effective algebra is specialized. -/
private theorem gluingAlgebraComp_inv_homEquiv
    {Z U V : Scheme.{u}} (c : U ⟶ Z) (d : V ⟶ U)
    (A : Under Z.sheaf) (B : Under V.sheaf)
    (m : (SchemeDescent.pullbackAlgebra d).obj
      ((SchemeDescent.pullbackAlgebra c).obj A) ⟶ B) :
    (SchemeDescent.pullbackAlgebraAdjunction (d ≫ c)).homEquiv A B
        ((SchemeDescent.pullbackAlgebraComp c d).inv.app A ≫ m) =
      ((SchemeDescent.pullbackAlgebraAdjunction c).comp
        (SchemeDescent.pullbackAlgebraAdjunction d)).homEquiv A B m ≫
        (SchemeDescent.pushforwardAlgebraComp c d).hom.app B := by
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc,
    SchemeDescent.pullbackAlgebraComp_inv_unit, Category.assoc,
    ← (SchemeDescent.pushforwardAlgebraComp c d).hom.naturality,
    ← Category.assoc, ← Adjunction.homEquiv_unit]

/-- The actual scheme arrow of a square has its original functions
map after composing direct images to a further base. -/
private theorem gluingSquareMap_directImage
    {T U V A A' : Scheme.{u}} (c : U ⟶ T) (p : V ⟶ U)
    (a : A ⟶ U) (d : A' ⟶ V) (l : A' ⟶ A)
    (s : IsPullback l d a p) :
    let t : Over.mk (d ≫ (p ≫ c)) ⟶ Over.mk (a ≫ c) :=
      Over.homMk l (by
        change l ≫ (a ≫ c) = d ≫ (p ≫ c)
        rw [← Category.assoc, s.w, Category.assoc])
    (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).hom ≫
        SchemeDescent.directImageStructureMap t =
      (SchemeDescent.pushforwardAlgebra c).map (SchemeDescent.squareAlgebraMap s) ≫
        (SchemeDescent.pushforwardAlgebraComp c p).hom.app (SchemeDescent.directImageStructure d) ≫
        (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp (p ≫ c) d).hom := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext W
  change 𝟙 _ ≫ l.appLE _ _ _ = (l.appLE _ _ _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Restricting a local total map is computed by the original
pullback square and the ordinary algebra composition comparison. -/
private theorem gluingLocalMap_baseChange
    {T U V A A' : Scheme.{u}} (C : SchemeDescent.QuasiCoherentAlgebra T)
    (B : Under T.sheaf) (global : C.algebraSheaf ≅ B)
    (c : U ⟶ T) (p : V ⟶ U) (a : A ⟶ U) (d : A' ⟶ V)
    (l : A' ⟶ A) (s : IsPullback l d a p) [IsAffineHom a]
    (e : (SchemeDescent.pullbackAlgebra c).obj B ≅ SchemeDescent.directImageStructure a) :
    let t : Over.mk (d ≫ (p ≫ c)) ⟶ Over.mk (a ≫ c) :=
      Over.homMk l (by
        change l ≫ (a ≫ c) = d ≫ (p ≫ c)
        rw [← Category.assoc, s.w, Category.assoc])
    t ≫ gluingLocalMap C B global c a e =
      gluingLocalMap C B global (p ≫ c) d
        ((SchemeDescent.pullbackAlgebraComp c p).symm.app B ≪≫
          (SchemeDescent.pullbackAlgebra p).mapIso e ≪≫ SchemeDescent.squareAlgebraIso s) := by
  dsimp only
  apply (SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv C.projection (d ≫ (p ≫ c))).injective
  rw [SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv_eq,
    SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv_eq,
    SchemeDescent.directImageStructureMap_comp,
    gluingLocalMap_coordinate, gluingLocalMap_coordinate]
  change (global.hom ≫ (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _ e.hom ≫ _) ≫ _ =
    global.hom ≫ (SchemeDescent.pullbackAlgebraAdjunction (p ≫ c)).homEquiv _ _
      ((SchemeDescent.pullbackAlgebraComp c p).inv.app B ≫
        ((SchemeDescent.pullbackAlgebra p).map e.hom ≫ (SchemeDescent.squareAlgebraIso s).hom)) ≫ _
  rw [gluingAlgebraComp_inv_homEquiv, Adjunction.comp_homEquiv]
  change _ = global.hom ≫
    ((SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _
      ((SchemeDescent.pullbackAlgebraAdjunction p).homEquiv _ _
        ((SchemeDescent.pullbackAlgebra p).map e.hom ≫
          (SchemeDescent.squareAlgebraIso s).hom)) ≫ _) ≫ _
  rw [Adjunction.homEquiv_naturality_left, SchemeDescent.squareAlgebraIso_homEquiv,
    Adjunction.homEquiv_naturality_right]
  simp only [Category.assoc]
  rw [gluingSquareMap_directImage]


/-- The literal factor comparison is the ordinary algebra composition
isomorphism, normalized before substituting an effective algebra. -/
private theorem gluingAlgebraFactorIso_comp
    {T U V : Scheme.{u}} (B : Under T.sheaf) (c : U ⟶ T) (p : V ⟶ U) :
    gluingAlgebraFactorIso B c (p ≫ c) p rfl =
      (SchemeDescent.pullbackAlgebraComp c p).symm.app B := by
  change gluingMapCatIsoApp
    (SchemeDescent.sheafAlgebrasPseudofunctor.mapComp' c.op.toLoc p.op.toLoc
      (p ≫ c).op.toLoc _) (𝟭 _) B = _
  simp only [op_comp, Quiver.Hom.comp_toLoc]
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

section LocalQuotient

variable {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
  (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
  (D : (quotientPseudofunctor action).DescentData cover.f)
  (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom)
  (BA : Under T.sheaf)
  (comparison : (SchemeDescent.sheafAlgebrasPseudofunctor.toDescentData cover.f).obj BA ≅
    quotientSheafAlgebraDescentData action cover D affine)
  (CS : SchemeDescent.QuasiCoherentAlgebra T) (global : CS.algebraSheaf ≅ BA)

local notation "component" =>
  gluingComparisonComponentIso SchemeDescent.sheafAlgebrasPseudofunctor cover.f comparison

local notation "FP" => SchemeDescent.sheafAlgebrasPseudofunctor

/-- The local total schemes map to the constructed global total by
the actual effective algebra counit and the affine universal property. -/
private def gluingLocalTotalMap (i : cover.I₀) :
    Over.mk ((D.obj i).torsor.total.hom ≫ cover.f i) ⟶ Over.mk (CS).projection :=
  gluingLocalMap CS BA global (cover.f i) (D.obj i).torsor.total.hom
    (gluingSheafComponentIso cover comparison i)

/-- Each constructed local total map is an actual pullback chart of
the original cover, rather than a chosen scheme-representation witness. -/
private theorem gluingLocalTotalMap_isPullback (i : cover.I₀) :
    IsPullback (gluingLocalTotalMap action cover D affine BA comparison CS global i).left
      (D.obj i).torsor.total.hom (CS).projection (cover.f i) := by
  letI := affine i
  exact gluingLocalMap_isPullback CS BA global
    (cover.f i) (D.obj i).torsor.total.hom (gluingSheafComponentIso cover comparison i)

/-- The actual algebra coordinate of a factorized test chart is
obtained from the ordinary effective counit and affine pullback. -/
private def gluingTestAlgebraIso
    {U : Scheme.{u}} (q : U ⟶ T) {i : cover.I₀}
    (p : U ⟶ cover.X i) (hp : p ≫ cover.f i = q) :
    ((FP).map q.op.toLoc).toFunctor.obj BA ≅
      SchemeDescent.directImageStructure ((D.obj i).baseChange p).torsor.total.hom := by
  letI := affine i
  exact gluingGenericFactorIso FP BA (cover.f i) q p hp ≪≫
    ((FP).map p.op.toLoc).toFunctor.mapIso (component i) ≪≫
    gluingQuotientPullbackAlgebraIso (D.obj i) p

/-- The actual local test coordinates are compatible with every
original quotient transition. This is the geometric overlap equation
used to glue the action and the map to the acted-on scheme. -/
private theorem gluingTestAlgebraIso_transition
    {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
    (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (gluingTestAlgebraIso action cover D affine BA comparison q p hp).hom ≫
        (quotientTotalAlgebraFunctor action U).map (D.hom q p r hp hr) =
      (gluingTestAlgebraIso action cover D affine BA comparison q r hr).hom := by
  letI := affine i
  letI := affine j
  have h := gluingGenericFactor_comm FP cover.f comparison q p r hp hr
  change ((FP).map p.op.toLoc).toFunctor.map (component i).hom ≫
      ((gluingQuotientPullbackAlgebraIso (D.obj i) p).hom ≫
        (quotientTotalAlgebraFunctor action U).map (D.hom q p r hp hr) ≫
        (gluingQuotientPullbackAlgebraIso (D.obj j) r).inv) =
    ((gluingGenericFactorIso FP BA (cover.f i) q p hp).inv ≫
      (gluingGenericFactorIso FP BA (cover.f j) q r hr).hom) ≫
      ((FP).map r.op.toLoc).toFunctor.map (component j).hom at h
  have e := gluing_overlap_comparison
    (gluingGenericFactorIso FP BA (cover.f i) q p hp)
    (gluingGenericFactorIso FP BA (cover.f j) q r hr)
    (((FP).map p.op.toLoc).toFunctor.map (component i).hom)
    (((FP).map r.op.toLoc).toFunctor.map (component j).hom)
    (gluingQuotientPullbackAlgebraIso (D.obj i) p ≪≫
      (quotientTotalAlgebraFunctor action U).mapIso (asIso (D.hom q p r hp hr)))
    (gluingQuotientPullbackAlgebraIso (D.obj j) r) h
  simpa only [gluingTestAlgebraIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    Category.assoc] using e


/-- A single data annotation connects the generic all-algebra
coordinate with its native algebra adjunction. -/
private def gluingNativeTestAlgebraIso
    {U : Scheme.{u}} (q : U ⟶ T) {i : cover.I₀}
    (p : U ⟶ cover.X i) (hp : p ≫ cover.f i = q) :
    (SchemeDescent.pullbackAlgebra q).obj BA ≅
      SchemeDescent.directImageStructure ((D.obj i).baseChange p).torsor.total.hom :=
  gluingTestAlgebraIso action cover D affine BA comparison q p hp

/-- On a literal composite, the test coordinate is given by the
original composition and affine pullback isomorphisms. -/
private theorem gluingNativeTestAlgebraIso_comp
    {U : Scheme.{u}} {i : cover.I₀} (p : U ⟶ cover.X i) :
    letI := affine i
    gluingNativeTestAlgebraIso action cover D affine BA comparison (p ≫ cover.f i) p rfl =
      (SchemeDescent.pullbackAlgebraComp (cover.f i) p).symm.app BA ≪≫
        (SchemeDescent.pullbackAlgebra p).mapIso (gluingSheafComponentIso cover comparison i) ≪≫
        quotientAlgebraPullbackIso (D.obj i) p := by
  letI := affine i
  change gluingAlgebraFactorIso BA (cover.f i) (p ≫ cover.f i) p rfl ≪≫ _ ≪≫ _ = _
  rw [gluingAlgebraFactorIso_comp]
  rfl

/-- Restriction of an original chart to every factorized test scheme
is exactly the map with the original effective algebra coordinate. -/
private theorem gluingLocalTotalMap_test
    {U : Scheme.{u}} (q : U ⟶ T) {i : cover.I₀}
    (p : U ⟶ cover.X i) (hp : p ≫ cover.f i = q) :
    pullback.fst (D.obj i).torsor.total.hom p ≫
        (gluingLocalTotalMap action cover D affine BA comparison CS global i).left =
      (gluingLocalMap CS BA global q ((D.obj i).baseChange p).torsor.total.hom
        (gluingNativeTestAlgebraIso action cover D affine BA comparison q p hp)).left := by
  subst q
  letI := affine i
  rw [gluingNativeTestAlgebraIso_comp]
  exact congrArg (fun f => f.left) (gluingLocalMap_baseChange CS BA global (cover.f i) p
    (D.obj i).torsor.total.hom (pullback.snd (D.obj i).torsor.total.hom p)
    (pullback.fst (D.obj i).torsor.total.hom p) (IsPullback.of_hasPullback _ _)
    (gluingSheafComponentIso cover comparison i))

/-- The inverse functions convention recovers the forward actual
quotient total map after applying the inverse quotient arrow. -/
private theorem gluingQuotientForwardFunctions
    {V : Scheme.{u}} {P Q : QuotientObject action V} (e : P ⟶ Q) :
    SchemeDescent.directImageStructureMap
      ((quotientTotalOverTest action V).map e :
        Over.mk P.torsor.total.hom ⟶ Over.mk Q.torsor.total.hom) =
      (quotientTotalAlgebraFunctor action V).map (inv e) := by
  change _ = SchemeDescent.directImageStructureMap
    ((quotientTotalOverTest action V).map (inv (inv e) : P ⟶ Q) :
      Over.mk P.torsor.total.hom ⟶ Over.mk Q.torsor.total.hom)
  rw [IsIso.inv_inv]

/-- The scheme charts retain every original actual quotient overlap. -/
private theorem gluingLocalTotalMap_transition
    {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
    (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (D.hom q p r hp hr).iso.iso.hom.left ≫
        pullback.fst (D.obj j).torsor.total.hom r ≫
        (gluingLocalTotalMap action cover D affine BA comparison CS global j).left =
      pullback.fst (D.obj i).torsor.total.hom p ≫
        (gluingLocalTotalMap action cover D affine BA comparison CS global i).left := by
  rw [gluingLocalTotalMap_test, gluingLocalTotalMap_test]
  have h := gluingTestAlgebraIso_transition action cover D affine BA comparison q p r hp hr
  have forward :
      (gluingNativeTestAlgebraIso action cover D affine BA comparison q r hr).hom ≫
        SchemeDescent.directImageStructureMap
          ((quotientTotalOverTest action U).map (D.hom q p r hp hr) :
            Over.mk ((D.obj i).baseChange p).torsor.total.hom ⟶
              Over.mk ((D.obj j).baseChange r).torsor.total.hom) =
      (gluingNativeTestAlgebraIso action cover D affine BA comparison q p hp).hom := by
    rw [gluingQuotientForwardFunctions]
    change (gluingTestAlgebraIso action cover D affine BA comparison q r hr).hom ≫ _ = _
    rw [← h, Category.assoc, ← CategoryTheory.Functor.map_comp,
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    change (gluingTestAlgebraIso action cover D affine BA comparison q p hp).hom ≫ 𝟙 _ =
      (gluingTestAlgebraIso action cover D affine BA comparison q p hp).hom
    exact Category.comp_id _
  exact congrArg (fun f => f.left) (gluingLocalMap_naturality CS BA global q
    ((D.obj i).baseChange p).torsor.total.hom ((D.obj j).baseChange r).torsor.total.hom
    (gluingNativeTestAlgebraIso action cover D affine BA comparison q p hp)
    (gluingNativeTestAlgebraIso action cover D affine BA comparison q r hr)
    ((quotientTotalOverTest action U).map (D.hom q p r hp hr)) forward)


/-- Original local total spaces form an actual fppf cover of the
constructed total scheme, because each chart is its original pullback. -/
private def gluingLocalTotalCover : SchemeDescent.FppfCover.{u,v} CS.spec :=
  Scheme.Cover.mkOfCovers cover.I₀ (fun i => (D.obj i).torsor.total.left)
    (fun i => (gluingLocalTotalMap action cover D affine BA comparison CS global i).left)
    (by
      intro x
      obtain ⟨i, z, hz⟩ := Scheme.Cover.exists_eq (cover.pullback₁ CS.projection) x
      let s := gluingLocalTotalMap_isPullback action cover D affine BA comparison CS global i
      refine ⟨i, s.isoPullback.inv z, ?_⟩
      exact (congrArg (fun f => f z) s.isoPullback_inv_fst).trans hz)
    (by
      intro i
      let s := gluingLocalTotalMap_isPullback action cover D affine BA comparison CS global i
      exact ⟨MorphismProperty.of_isPullback s.flip (cover.map_prop i).1,
        MorphismProperty.of_isPullback s.flip (cover.map_prop i).2⟩)

/-- A transition point is determined by its actual test projection
and its common image in the constructed total space. -/
private theorem gluingLocalTotalPoint_transition
    {U V : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
    (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    (x : V ⟶ ((D.obj i).baseChange p).torsor.total.left)
    (y : V ⟶ ((D.obj j).baseChange r).torsor.total.left)
    (base : x ≫ ((D.obj i).baseChange p).torsor.total.hom =
      y ≫ ((D.obj j).baseChange r).torsor.total.hom)
    (total : x ≫ pullback.fst (D.obj i).torsor.total.hom p ≫
        (gluingLocalTotalMap action cover D affine BA comparison CS global i).left =
      y ≫ pullback.fst (D.obj j).torsor.total.hom r ≫
        (gluingLocalTotalMap action cover D affine BA comparison CS global j).left) :
    x ≫ (D.hom q p r hp hr).iso.iso.hom.left = y := by
  let s := (IsPullback.of_hasPullback (D.obj j).torsor.total.hom r).paste_horiz
    (gluingLocalTotalMap_isPullback action cover D affine BA comparison CS global j)
  apply s.hom_ext
  · simpa only [Category.assoc, gluingLocalTotalMap_transition] using total
  · have over : (D.hom q p r hp hr).iso.iso.hom.left ≫
        pullback.snd (D.obj j).torsor.total.hom r =
          pullback.snd (D.obj i).torsor.total.hom p := (D.hom q p r hp hr).overTest
    rw [Category.assoc, over]
    exact base

/-- Every original local equivariant map has compatible actual maps
on the constructed total-space cover. -/
private theorem gluingLocalMapToX_compatible :
    Presieve.Arrows.Compatible (yoneda.obj X.left)
      (gluingLocalTotalCover action cover D affine BA comparison CS global).f
      (fun i => (D.obj i).map.left) := by
  intro i j V x y equal
  change x ≫ (gluingLocalTotalMap action cover D affine BA comparison CS global i).left =
    y ≫ (gluingLocalTotalMap action cover D affine BA comparison CS global j).left at equal
  let p := x ≫ (D.obj i).torsor.total.hom
  let r := y ≫ (D.obj j).torsor.total.hom
  let q := p ≫ cover.f i
  have hr : r ≫ cover.f j = q := by
    change (y ≫ (D.obj j).torsor.total.hom) ≫ cover.f j =
      (x ≫ (D.obj i).torsor.total.hom) ≫ cover.f i
    have wi : (gluingLocalTotalMap action cover D affine BA comparison CS global i).left ≫
        CS.projection = (D.obj i).torsor.total.hom ≫ cover.f i :=
      (gluingLocalTotalMap action cover D affine BA comparison CS global i).w
    have wj : (gluingLocalTotalMap action cover D affine BA comparison CS global j).left ≫
        CS.projection = (D.obj j).torsor.total.hom ≫ cover.f j :=
      (gluingLocalTotalMap action cover D affine BA comparison CS global j).w
    simpa only [Category.assoc, wi, wj] using
      congrArg (fun z => z ≫ CS.projection) equal.symm
  let xi : V ⟶ ((D.obj i).baseChange p).torsor.total.left :=
    pullback.lift x (𝟙 V) (by simp only [Category.id_comp]; rfl)
  let yj : V ⟶ ((D.obj j).baseChange r).torsor.total.left :=
    pullback.lift y (𝟙 V) (by simp only [Category.id_comp]; rfl)
  have xy := gluingLocalTotalPoint_transition action cover D affine BA comparison CS global
    q p r rfl hr xi yj
    (by exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
    (by simpa only [xi, yj, ← Category.assoc, pullback.lift_fst] using equal)
  have e := congrArg (fun t => xi ≫ t.left) (D.hom q p r rfl hr).preservesMap
  change xi ≫ ((D.hom q p r rfl hr).iso.iso.hom.left ≫
      (pullback.fst (D.obj j).torsor.total.hom r ≫ (D.obj j).map.left)) =
    xi ≫ (pullback.fst (D.obj i).torsor.total.hom p ≫ (D.obj i).map.left) at e
  rw [← Category.assoc, xy] at e
  simpa only [xi, yj, ← Category.assoc, pullback.lift_fst] using e.symm

/-- The original equivariant maps descend to an actual map from the
constructed total scheme to the acted-on scheme. -/
private def gluingTotalMapToX : CS.spec ⟶ X.left :=
  Classical.choose (SchemeDescent.fppfSchemeMaps_existUnique
    (gluingLocalTotalCover action cover D affine BA comparison CS global)
    (fun i => (D.obj i).map.left)
    (gluingLocalMapToX_compatible action cover D affine BA comparison CS global))

/-- The descended map recovers every original local map. -/
private theorem gluingTotalMapToX_local (i : cover.I₀) :
    (gluingLocalTotalMap action cover D affine BA comparison CS global i).left ≫
        gluingTotalMapToX action cover D affine BA comparison CS global = (D.obj i).map.left :=
  (Classical.choose_spec (SchemeDescent.fppfSchemeMaps_existUnique
    (gluingLocalTotalCover action cover D affine BA comparison CS global)
    (fun i => (D.obj i).map.left)
    (gluingLocalMapToX_compatible action cover D affine BA comparison CS global))).1 i

end LocalQuotient


/-- The unit diagram gives the pointwise right unit law before
specialization to native group-scheme pullbacks. -/
private theorem gluingActionPoint_one
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (M X : C) [MonObj M] (a : X ⊗ M ⟶ X)
    (unit : (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) ≫ a = 𝟙 X)
    {U : C} (x : U ⟶ X) : CartesianMonoidalCategory.lift x (1 : U ⟶ M) ≫ a = x := by
  have h : CartesianMonoidalCategory.lift x (1 : U ⟶ M) =
      x ≫ (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]
  rw [h, Category.assoc, Category.assoc, unit, Category.comp_id]

/-- The action associativity diagram gives the pointwise group law. -/
private theorem gluingActionPoint_mul
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (M X : C) [MonObj M] (a : X ⊗ M ⟶ X)
    (assoc : (α_ X M M).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫ a = (a ⊗ₘ 𝟙 M) ≫ a)
    {U : C} (x : U ⟶ X) (g h : U ⟶ M) :
    CartesianMonoidalCategory.lift x (g * h) ≫ a =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x g ≫ a) h ≫ a := by
  have e := congrArg (fun z => CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift x g) h ≫ z) assoc
  simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc,
    CartesianMonoidalCategory.lift_lift_associator_hom_assoc, Category.comp_id,
    Hom.mul_def] using e

/-- A base-preserving action over the coefficient scheme acts on
points over the actual test scheme. Its target lift is proved using
the original preservation equation. -/
private def gluingNativeActionPoint
    {S T : Scheme.{u}} {G : Grp (Over S)} (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction G ((Over.map b).obj P))
    (preserves : a.action.left ≫ P.hom =
      (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left ≫ P.hom)
    (U : Over T) (x : U ⟶ P) (g : U ⟶ (groupBaseChange G b).X) : U ⟶ P :=
  Over.homMk (CartesianMonoidalCategory.lift ((Over.map b).map x)
    (groupBaseChangePoints G b U g) ≫ a.action).left (by
      have hf := congrArg (fun e => e.left) (CartesianMonoidalCategory.lift_fst
        ((Over.map b).map x) (groupBaseChangePoints G b U g))
      change (CartesianMonoidalCategory.lift ((Over.map b).map x)
        (groupBaseChangePoints G b U g)).left ≫
          (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left = x.left at hf
      change ((CartesianMonoidalCategory.lift ((Over.map b).map x)
        (groupBaseChangePoints G b U g)).left ≫ a.action.left) ≫ P.hom = U.hom
      rw [Category.assoc, preserves, ← Category.assoc, hf]
      exact x.w)

/-- The constructed action points are natural in actual test maps. -/
private theorem gluingNativeActionPoint_natural
    {S T : Scheme.{u}} {G : Grp (Over S)} (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction G ((Over.map b).obj P))
    (preserves : a.action.left ≫ P.hom =
      (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left ≫ P.hom)
    {U V : Over T} (f : V ⟶ U) (x : U ⟶ P) (g : U ⟶ (groupBaseChange G b).X) :
    gluingNativeActionPoint b P a preserves V (f ≫ x) (f ≫ g) =
      f ≫ gluingNativeActionPoint b P a preserves U x g := by
  have hg : groupBaseChangePoints G b V (f ≫ g) =
      (Over.map b).map f ≫ groupBaseChangePoints G b U g := by
    apply Over.OverMorphism.ext
    exact congrArg (fun e => e.left) (groupBaseChangePoints_natural G b f g)
  apply Over.OverMorphism.ext
  change (CartesianMonoidalCategory.lift ((Over.map b).map (f ≫ x))
    (groupBaseChangePoints G b V (f ≫ g)) ≫ a.action).left = _
  rw [CategoryTheory.Functor.map_comp, hg, ← CartesianMonoidalCategory.comp_lift, Category.assoc]
  rfl

/-- The original unit law is retained over the native test base. -/
private theorem gluingNativeActionPoint_one
    {S T : Scheme.{u}} {G : Grp (Over S)} (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction G ((Over.map b).obj P))
    (preserves : a.action.left ≫ P.hom =
      (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left ≫ P.hom)
    (U : Over T) (x : U ⟶ P) : gluingNativeActionPoint b P a preserves U x 1 = x := by
  have h1 : groupBaseChangePoints G b U (1 : U ⟶ (groupBaseChange G b).X) = 1 :=
    (groupBaseChangePointsMulEquiv G b U).map_one
  apply Over.OverMorphism.ext
  change (CartesianMonoidalCategory.lift ((Over.map b).map x)
    (groupBaseChangePoints G b U 1) ≫ a.action).left = _
  rw [h1]
  exact congrArg (fun e => e.left) (gluingActionPoint_one G.X ((Over.map b).obj P) a.action a.unit
    ((Over.map b).map x))

/-- The native group base-change equivalence retains multiplication
and the iterated action over the actual test scheme. -/
private theorem gluingNativeActionPoint_mul
    {S T : Scheme.{u}} {G : Grp (Over S)} (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction G ((Over.map b).obj P))
    (preserves : a.action.left ≫ P.hom =
      (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left ≫ P.hom)
    (U : Over T) (x : U ⟶ P) (g h : U ⟶ (groupBaseChange G b).X) :
    gluingNativeActionPoint b P a preserves U x (g * h) =
      gluingNativeActionPoint b P a preserves U (gluingNativeActionPoint b P a preserves U x g) h := by
  have hm : groupBaseChangePoints G b U (g * h) =
      groupBaseChangePoints G b U g * groupBaseChangePoints G b U h :=
    (groupBaseChangePointsMulEquiv G b U).map_mul g h
  have hx : (Over.map b).map (gluingNativeActionPoint b P a preserves U x g) =
      CartesianMonoidalCategory.lift ((Over.map b).map x) (groupBaseChangePoints G b U g) ≫ a.action := by
    apply Over.OverMorphism.ext
    rfl
  apply Over.OverMorphism.ext
  change (CartesianMonoidalCategory.lift ((Over.map b).map x)
      (groupBaseChangePoints G b U (g * h)) ≫ a.action).left =
    (CartesianMonoidalCategory.lift ((Over.map b).map (gluingNativeActionPoint b P a preserves U x g))
      (groupBaseChangePoints G b U h) ≫ a.action).left
  rw [hm, hx]
  exact congrArg (fun e => e.left) (gluingActionPoint_mul G.X ((Over.map b).obj P) a.action a.assoc
    ((Over.map b).map x) (groupBaseChangePoints G b U g) (groupBaseChangePoints G b U h))

/-- An action preserving its actual test-base map induces the native
action of the pulled-back group. This supplies the reverse direction
of `actionOverOriginalBase` for geometric torsor descent. -/
def RightSchemeAction.overTest
    {S T : Scheme.{u}} {G : Grp (Over S)} (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction G ((Over.map b).obj P))
    (preserves : a.action.left ≫ P.hom =
      (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left ≫ P.hom) :
    RightSchemeAction (groupBaseChange G b) P :=
  RightSchemeAction.ofPoints (groupBaseChange G b) P (gluingNativeActionPoint b P a preserves)
    (gluingNativeActionPoint_natural b P a preserves)
    (gluingNativeActionPoint_one b P a preserves)
    (gluingNativeActionPoint_mul b P a preserves)

/-- Naturality evaluates an action constructed from points at every
actual pair of test points, before any native specialization. -/
private theorem gluingPointAction_eval
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X G : C) (a : ∀ U : C, (U ⟶ X) → (U ⟶ G) → (U ⟶ X))
    (natural : ∀ {U V : C} (f : V ⟶ U) (x : U ⟶ X) (g : U ⟶ G),
      a V (f ≫ x) (f ≫ g) = f ≫ a U x g)
    {U : C} (x : U ⟶ X) (g : U ⟶ G) :
    CartesianMonoidalCategory.lift x g ≫
      a (X ⊗ G) (CartesianMonoidalCategory.fst X G) (CartesianMonoidalCategory.snd X G) =
        a U x g := by
  rw [← natural]
  simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]

/-- The native test-base action recovers the original actual action
on every pair of test points with the native group base-change map. -/
theorem RightSchemeAction.overTest_points
    {S T : Scheme.{u}} {G : Grp (Over S)} (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction G ((Over.map b).obj P))
    (preserves : a.action.left ≫ P.hom =
      (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left ≫ P.hom)
    (U : Over T) (x : U ⟶ P) (g : U ⟶ (groupBaseChange G b).X) :
    (Over.map b).map (CartesianMonoidalCategory.lift x g ≫
      (RightSchemeAction.overTest b P a preserves).action) =
      CartesianMonoidalCategory.lift ((Over.map b).map x)
        (groupBaseChangePoints G b U g) ≫ a.action := by
  have h := gluingPointAction_eval P (groupBaseChange G b).X
    (gluingNativeActionPoint b P a preserves)
    (gluingNativeActionPoint_natural b P a preserves) x g
  change CartesianMonoidalCategory.lift x g ≫
    (RightSchemeAction.overTest b P a preserves).action = _ at h
  rw [h]
  apply Over.OverMorphism.ext
  rfl

/-- Restricting the constructed native test-base action to the
coefficient base recovers the original actual action morphism. -/
theorem RightSchemeAction.actionOverOriginalBase_overTest
    {S T : Scheme.{u}} {G : Grp (Over S)} (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction G ((Over.map b).obj P))
    (preserves : a.action.left ≫ P.hom =
      (CartesianMonoidalCategory.fst ((Over.map b).obj P) G.X).left ≫ P.hom) :
    (actionOverOriginalBase b G P (RightSchemeAction.overTest b P a preserves)).action = a.action := by
  let R := (Over.map b).obj P
  let A := R ⊗ G.X
  let x : A ⟶ R := CartesianMonoidalCategory.fst _ _
  let g : A ⟶ G.X := CartesianMonoidalCategory.snd _ _
  let U : Over T := Over.mk (x.left ≫ P.hom)
  let xv : U ⟶ P := Over.homMk x.left rfl
  let gs : (Over.map b).obj U ⟶ G.X := Over.homMk g.left (by
    change g.left ≫ G.X.hom = (x.left ≫ P.hom) ≫ b
    simpa only [Category.assoc] using g.w.trans x.w.symm)
  let gv := (groupBaseChangePoints G b U).symm gs
  have hg : groupBaseChangePoints G b U gv = gs := Equiv.apply_symm_apply _ _
  have hr := actionOverOriginalBase_points b G P (RightSchemeAction.overTest b P a preserves) U xv gv
  have hn := RightSchemeAction.overTest_points b P a preserves U xv gv
  rw [hg] at hr hn
  have he := hr.trans hn
  have hid : (CartesianMonoidalCategory.lift ((Over.map b).map xv) gs).left = 𝟙 A.left := by
    change pullback.lift x.left g.left (x.w.trans g.w.symm) = 𝟙 A.left
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.id_comp]
      rfl
    · rw [pullback.lift_snd, Category.id_comp]
      rfl
  apply Over.OverMorphism.ext
  have h := congrArg (fun e => e.left) he
  simpa only [Over.comp_left, hid, Category.id_comp] using h

section ActualQuotient

variable {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
  (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
  (D : (quotientPseudofunctor action).DescentData cover.f)
  (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom)

local notation "QA" => quotientAlgebraDescentData action cover D affine
local notation "BA" => ObjectProperty.FullSubcategory.obj (SchemeDescent.algebraDescendedObject cover QA)
local notation "CS" => affineTotalOfAlgebraDatum cover QA

/-- The generic quasi-coherent lift retains the original ordinary
functions datum after the canonical inclusion. -/
private def gluingQuotientForgetIso :
    gluingForgetAlgebraDatum cover QA ≅ quotientSheafAlgebraDescentData action cover D affine :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro U q i j p r hp hr
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    have h := gluingForgetAlgebraDatum_hom cover QA q p r hp hr
    rw [quotientAlgebraDescentData_hom] at h
    exact h.symm)

/-- The effective algebra counit gives an actual all-algebra
comparison with the original quotient functions datum. -/
private def gluingQuotientComparison :
    (SchemeDescent.sheafAlgebrasPseudofunctor.toDescentData cover.f).obj BA ≅
      quotientSheafAlgebraDescentData action cover D affine :=
  gluingAlgebraComparison cover QA ≪≫ gluingQuotientForgetIso action cover D affine

/-- The original local total scheme maps to the constructed global
scheme by the actual effective algebra counit. -/
private def gluingActualLocalMap (i : cover.I₀) :
    Over.mk ((D.obj i).torsor.total.hom ≫ cover.f i) ⟶ Over.mk (CS).projection :=
  gluingLocalTotalMap action cover D affine BA (gluingQuotientComparison action cover D affine)
    CS (SchemeDescent.QuasiCoherentAlgebra.ofSheaf_algebraSheafIso _ _) i

/-- Every original local total space is the actual scheme pullback
of the constructed global total along the original covering map. -/
private theorem gluingActualLocalMap_isPullback (i : cover.I₀) :
    IsPullback (gluingActualLocalMap action cover D affine i).left
      (D.obj i).torsor.total.hom (CS).projection (cover.f i) :=
  gluingLocalTotalMap_isPullback action cover D affine BA
    (gluingQuotientComparison action cover D affine) CS
    (SchemeDescent.QuasiCoherentAlgebra.ofSheaf_algebraSheafIso _ _) i

/-- The actual effective algebra coordinate on a factorized test
scheme, keeping the original quotient total space as its target. -/
private def gluingActualTestAlgebraIso
    {U : Scheme.{u}} (q : U ⟶ T) {i : cover.I₀}
    (p : U ⟶ cover.X i) (hp : p ≫ cover.f i = q) :
    (SchemeDescent.sheafAlgebrasPseudofunctor.map q.op.toLoc).toFunctor.obj BA ≅
      SchemeDescent.directImageStructure ((D.obj i).baseChange p).torsor.total.hom :=
  gluingTestAlgebraIso action cover D affine BA
    (gluingQuotientComparison action cover D affine) q p hp

/-- The constructed actual algebra coordinates retain every original
quotient overlap equation after effective descent. -/
private theorem gluingActualTestAlgebraIso_transition
    {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
    (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (gluingActualTestAlgebraIso action cover D affine q p hp).hom ≫
        (quotientTotalAlgebraFunctor action U).map (D.hom q p r hp hr) =
      (gluingActualTestAlgebraIso action cover D affine q r hr).hom :=
  gluingTestAlgebraIso_transition action cover D affine BA
    (gluingQuotientComparison action cover D affine) q p r hp hr

end ActualQuotient


/-- The actual total-space geometry constructed by effective algebra
descent. All fields retain native scheme maps and original quotient
transitions; the action is constructed separately from these charts. -/
structure QuotientTotalGeometry
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f) where
  base : T ⟶ S
  base_eq : ∀ i, cover.f i ≫ base = (D.obj i).base
  total : Over T
  chart : ∀ i, (D.obj i).torsor.total.left ⟶ total.left
  chart_isPullback : ∀ i, IsPullback (chart i) (D.obj i).torsor.total.hom total.hom (cover.f i)
  transition : ∀ {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
    (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
    (D.hom q p r hp hr).iso.iso.hom.left ≫
      pullback.fst (D.obj j).torsor.total.hom r ≫ chart j =
      pullback.fst (D.obj i).torsor.total.hom p ≫ chart i
  map : Over.mk (total.hom ≫ base) ⟶ X
  map_local : ∀ i, chart i ≫ map.left = (D.obj i).map.left

/-- Effective descent of actual affine torsor-total algebras constructs
the geometric total, all pullback charts, and the map to the acted-on scheme. -/
def quotientTotalGeometry_of_affine_locals
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom) :
    QuotientTotalGeometry action cover D := by
  let QA := quotientAlgebraDescentData action cover D affine
  let B := (SchemeDescent.algebraDescendedObject cover QA).obj
  let C := affineTotalOfAlgebraDatum cover QA
  let co := gluingQuotientComparison action cover D affine
  let gi : C.algebraSheaf ≅ B := SchemeDescent.QuasiCoherentAlgebra.ofSheaf_algebraSheafIso _ _
  let b := Classical.choose (quotientDescent_existsUnique_base action cover D)
  have hb : ∀ i, cover.f i ≫ b = (D.obj i).base :=
    (Classical.choose_spec (quotientDescent_existsUnique_base action cover D)).1
  let m := gluingTotalMapToX action cover D affine B co C gi
  refine
    { base := b
      base_eq := hb
      total := Over.mk C.projection
      chart := fun i => (gluingLocalTotalMap action cover D affine B co C gi i).left
      chart_isPullback := gluingLocalTotalMap_isPullback action cover D affine B co C gi
      transition := by
        intro U q i j p r hp hr
        exact gluingLocalTotalMap_transition action cover D affine B co C gi q p r hp hr
      map := Over.homMk m ?_
      map_local := gluingTotalMapToX_local action cover D affine B co C gi }
  change m ≫ X.hom = C.projection ≫ b
  apply SchemeDescent.fppfCover_hom_ext
    (gluingLocalTotalCover action cover D affine B co C gi)
  intro i
  change (gluingLocalTotalMap action cover D affine B co C gi i).left ≫ (m ≫ X.hom) =
    (gluingLocalTotalMap action cover D affine B co C gi i).left ≫ (C.projection ≫ b)
  have hm : (gluingLocalTotalMap action cover D affine B co C gi i).left ≫ m =
      (D.obj i).map.left := gluingTotalMapToX_local action cover D affine B co C gi i
  have hc : (gluingLocalTotalMap action cover D affine B co C gi i).left ≫ C.projection =
      (D.obj i).torsor.total.hom ≫ cover.f i :=
    (gluingLocalTotalMap action cover D affine B co C gi i).w
  have hx : (D.obj i).map.left ≫ X.hom =
      (D.obj i).torsor.total.hom ≫ (D.obj i).base := (D.obj i).map.w
  calc
    _ = ((gluingLocalTotalMap action cover D affine B co C gi i).left ≫ m) ≫ X.hom :=
      (Category.assoc _ _ _).symm
    _ = (D.obj i).map.left ≫ X.hom := congrArg (· ≫ X.hom) hm
    _ = (D.obj i).torsor.total.hom ≫ (D.obj i).base := hx
    _ = (D.obj i).torsor.total.hom ≫ (cover.f i ≫ b) :=
      congrArg ((D.obj i).torsor.total.hom ≫ ·) (hb i).symm
    _ = ((D.obj i).torsor.total.hom ≫ cover.f i) ≫ b := (Category.assoc _ _ _).symm
    _ = ((gluingLocalTotalMap action cover D affine B co C gi i).left ≫ C.projection) ≫ b :=
      congrArg (· ≫ b) hc.symm
    _ = _ := Category.assoc _ _ _

/-- An affine acting group supplies every local affineness hypothesis
from the torsors' actual trivializing covers. -/
def quotientAffineTotalGeometry
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom]
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f) :
    QuotientTotalGeometry action (quotientAffineRefinementCover action cover D)
      (quotientAffineRefinementData action cover D) :=
  quotientTotalGeometry_of_affine_locals action
    (quotientAffineRefinementCover action cover D) (quotientAffineRefinementData action cover D)
    (quotientAffineRefinementData_affine action cover D)

/-- The constructed actual pullback charts form an fppf cover of the
constructed total space, with precisely the original local total schemes. -/
def QuotientTotalGeometry.totalCover
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {cover : SchemeDescent.FppfCover.{u,v} T}
    {D : (quotientPseudofunctor action).DescentData cover.f}
    (Q : QuotientTotalGeometry action cover D) : SchemeDescent.FppfCover.{u,v} Q.total.left :=
  Scheme.Cover.mkOfCovers cover.I₀ (fun i => (D.obj i).torsor.total.left) Q.chart
    (by
      intro x
      obtain ⟨i, z, hz⟩ :=
        Scheme.Cover.exists_eq (cover.pullback₁ Q.total.hom) x
      let s := Q.chart_isPullback i
      refine ⟨i, s.isoPullback.inv z, ?_⟩
      exact (congrArg (fun f => f z) s.isoPullback_inv_fst).trans hz)
    (by
      intro i
      let s := Q.chart_isPullback i
      exact ⟨MorphismProperty.of_isPullback s.flip (cover.map_prop i).1,
        MorphismProperty.of_isPullback s.flip (cover.map_prop i).2⟩)

/-- Original quotient transitions transport exactly those test points
with the same test projection and the same image in the glued total. -/
theorem QuotientTotalGeometry.point_transition
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {cover : SchemeDescent.FppfCover.{u,v} T}
    {D : (quotientPseudofunctor action).DescentData cover.f}
    (Q : QuotientTotalGeometry action cover D)
    {U V : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
    (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    (x : V ⟶ ((D.obj i).baseChange p).torsor.total.left)
    (y : V ⟶ ((D.obj j).baseChange r).torsor.total.left)
    (base : x ≫ ((D.obj i).baseChange p).torsor.total.hom =
      y ≫ ((D.obj j).baseChange r).torsor.total.hom)
    (total : x ≫ pullback.fst (D.obj i).torsor.total.hom p ≫ Q.chart i =
      y ≫ pullback.fst (D.obj j).torsor.total.hom r ≫ Q.chart j) :
    x ≫ (D.hom q p r hp hr).iso.iso.hom.left = y := by
  let s := (IsPullback.of_hasPullback (D.obj j).torsor.total.hom r).paste_horiz
    (Q.chart_isPullback j)
  apply s.hom_ext
  · simpa only [Category.assoc, Q.transition] using total
  · have over : (D.hom q p r hp hr).iso.iso.hom.left ≫
        pullback.snd (D.obj j).torsor.total.hom r =
          pullback.snd (D.obj i).torsor.total.hom p := (D.hom q p r hp hr).overTest
    rw [Category.assoc, over]
    exact base

end

end SHIGURE.StackGeometry
