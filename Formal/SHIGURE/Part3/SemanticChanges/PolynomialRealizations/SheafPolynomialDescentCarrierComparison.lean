import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPseudofunctor
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialHomDescent
import Formal.SHIGURE.Part2.Schemes.StrongTransDescent

/-! # The actual polynomial comparison and all its morphisms

The comparison is mathlib's descent comparison of the original polynomial
model pseudofunctor. A sortwise strong transformation gives genuine module
descent data. Compatible model arrows descend through the already proved
all-arrow theorem, using the original descent morphism's transition square.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Opposite SchemeDescent

variable (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)

/-- Forget a polynomial model to its original quasi-coherent carrier at one sort. -/
def polynomialQuasiCoherentCarrier (X : Scheme.{u}) (s : T.signature.SortType) :
    SheafPolynomialModel X T rank d ⥤ quasiCoherentModulesPseudofunctor.obj (.mk (op X)) where
  obj A := ⟨A.str.carrier s, (A.carrierRank s).1.quasiCoherent⟩
  map H := ObjectProperty.homMk (H.onSort s)
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- Carrier forgetting commutes with the actual module pullback on objects and all arrows. -/
def polynomialCarrierPullbackIso {X Y : Scheme.{u}} (f : Y ⟶ X) (s : T.signature.SortType) :
    sheafPolynomialModelPullback f ⋙ polynomialQuasiCoherentCarrier T rank d Y s ≅
      polynomialQuasiCoherentCarrier T rank d X s ⋙
        (quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (Iso.refl _)) (by
    intro A B H
    apply ObjectProperty.hom_ext
    change (Scheme.Modules.pullback f).map (H.onSort s) ≫ 𝟙 _ =
      𝟙 _ ≫ (Scheme.Modules.pullback f).map (H.onSort s)
    simp only [Category.id_comp, Category.comp_id])

/-- Polynomial carriers form a strong transformation to the existing actual module pseudofunctor. -/
def polynomialCarrierStrongTrans (s : T.signature.SortType) :
    StrongTrans (sheafPolynomialModelsPseudofunctor T rank d) quasiCoherentModulesPseudofunctor where
  app X := (polynomialQuasiCoherentCarrier T rank d X.as.unop s).toCatHom
  naturality f := Cat.Hom.isoMk (polynomialCarrierPullbackIso T rank d f.as.unop s)
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have h : η = 𝟙 _ := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackId X.as.unop).hom.app (A.str.carrier s)) =
      (Scheme.Modules.pullbackId X.as.unop).hom.app (A.str.carrier s) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app (A.str.carrier s)) =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app (A.str.carrier s) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (Scheme.Modules.pullback g.as.unop).map (𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [(Scheme.Modules.pullback g.as.unop).map_id]
    rfl

variable {X : Scheme.{u}} (cover : FppfCover.{u,v} X)

/-- The original polynomial descent objects, with all original transitions and compatible arrows. -/
abbrev FppfPolynomialDescentData :=
  (sheafPolynomialModelsPseudofunctor T rank d).DescentData cover.f

/-- The comparison is the actual mathlib restriction functor of the polynomial pseudofunctor. -/
abbrev fppfPolynomialComparison :=
  (sheafPolynomialModelsPseudofunctor T rank d).toDescentData cover.f

/-- Apply the sortwise strong transformation to the entire original model descent datum. -/
def polynomialCarrierDescentData (D : FppfPolynomialDescentData T rank d cover)
    (s : T.signature.SortType) : FppfModuleDescentData cover :=
  (strongTransDescentFunctor (polynomialCarrierStrongTrans T rank d s) cover.f).obj D

/-- The carrier datum retains the exact original local module at every cover member. -/
@[simp] theorem polynomialCarrierDescentData_obj
    (D : FppfPolynomialDescentData T rank d cover) (s : T.signature.SortType) (i : cover.I₀) :
    ((polynomialCarrierDescentData T rank d cover D s).obj i).obj = (D.obj i).str.carrier s := rfl

/-- Its original local rank proof supplies the carrier datum's stipulated rank. -/
theorem polynomialCarrierDescentData_rank (D : FppfPolynomialDescentData T rank d cover)
    (s : T.signature.SortType) (i : cover.I₀) :
    IsFiniteLocallyFreeOfRank ((polynomialCarrierDescentData T rank d cover D s).obj i).obj (rank s) :=
  (D.obj i).carrierRank s

/-- The carrier datum reads each actual model transition as its complete native module map. -/
theorem polynomialCarrierDescentData_hom (D : FppfPolynomialDescentData T rank d cover)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (s : T.signature.SortType) :
    ((polynomialCarrierDescentData T rank d cover D s).hom q p r hp hr).hom =
      (D.hom q p r hp hr).onSort s := by
  change (𝟙 _ ≫ (D.hom q p r hp hr).onSort s ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- The compatibility of an abstract module descent morphism is its native sheaf-map square. -/
theorem moduleDatumMap_comm {A B : FppfModuleDescentData cover} (m : A ⟶ B)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map (m.hom i).hom ≫ (B.hom q p r hp hr).hom =
      (A.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (m.hom j).hom := by
  have h := congrArg (fun k => k.hom) (m.comm q p r hp hr)
  change (Scheme.Modules.pullback p).map (m.hom i).hom ≫ (B.hom q p r hp hr).hom =
    (A.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (m.hom j).hom at h
  exact h

/-- Abstract functor identity laws cancel the identity maps in a module comparison square. -/
theorem cancelMappedIdentitySquare
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    (F : C₁ ⥤ C₃) (G : C₂ ⥤ C₃) (A : C₁) (B : C₂)
    {a b : F.obj A ⟶ G.obj B}
    (h : F.map (𝟙 A) ≫ a = b ≫ G.map (𝟙 B)) : a = b := by
  simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id] using h

/-- Form the strong comparison with abstract pseudofunctors, before specializing any model implementation. -/
private def carrierStrongCanonicalIso
    {C : Type*} [Category C] {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α : StrongTrans F G) {S : C} {J : Type*} {U : J → C} (f : ∀ i, U i ⟶ S)
    (A : F.obj (.mk (op S))) :
    (strongTransDescentFunctor α f).obj ((F.toDescentData f).obj A) ≅
      (G.toDescentData f).obj ((α.app (.mk (op S))).toFunctor.obj A) :=
  (strongTransToDescentDataIso α f).app A

/-- The abstract comparison retains its original forward strong naturality component. -/
private theorem carrierStrongCanonicalIso_hom_hom
    {C : Type*} [Category C] {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α : StrongTrans F G) {S : C} {J : Type*} {U : J → C} (f : ∀ i, U i ⟶ S)
    (A : F.obj (.mk (op S))) (i : J) :
    ((carrierStrongCanonicalIso α f A).hom).hom i =
      (α.naturality (f i).op.toLoc).hom.toNatTrans.app A :=
  strongTransToDescentDataIso_hom_app_hom α f A i

/-- The abstract comparison retains its original inverse strong naturality component. -/
private theorem carrierStrongCanonicalIso_inv_hom
    {C : Type*} [Category C] {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α : StrongTrans F G) {S : C} {J : Type*} {U : J → C} (f : ∀ i, U i ⟶ S)
    (A : F.obj (.mk (op S))) (i : J) :
    ((carrierStrongCanonicalIso α f A).inv).hom i =
      (α.naturality (f i).op.toLoc).inv.toNatTrans.app A :=
  strongTransToDescentDataIso_inv_app_hom α f A i

/-- Conjugate a canonical comparison arrow while both pseudofunctors remain abstract. -/
private def carrierStrongComparisonMap
    {C : Type*} [Category C] {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α : StrongTrans F G) {S : C} {J : Type*} {U : J → C} (f : ∀ i, U i ⟶ S)
    {A B : F.obj (.mk (op S))}
    (m : (F.toDescentData f).obj A ⟶ (F.toDescentData f).obj B) :
    (G.toDescentData f).obj ((α.app (.mk (op S))).toFunctor.obj A) ⟶
      (G.toDescentData f).obj ((α.app (.mk (op S))).toFunctor.obj B) :=
  (carrierStrongCanonicalIso α f A).inv ≫ (strongTransDescentFunctor α f).map m ≫
    (carrierStrongCanonicalIso α f B).hom

/-- Abstract conjugation retains each original fiber map between the strong naturality comparisons. -/
private theorem carrierStrongComparisonMap_hom
    {C : Type*} [Category C] {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α : StrongTrans F G) {S : C} {J : Type*} {U : J → C} (f : ∀ i, U i ⟶ S)
    {A B : F.obj (.mk (op S))}
    (m : (F.toDescentData f).obj A ⟶ (F.toDescentData f).obj B) (i : J) :
    (carrierStrongComparisonMap α f m).hom i =
      (α.naturality (f i).op.toLoc).inv.toNatTrans.app A ≫
        (α.app (.mk (op (U i)))).toFunctor.map (m.hom i) ≫
          (α.naturality (f i).op.toLoc).hom.toNatTrans.app B := by
  simp only [carrierStrongComparisonMap, DescentData.comp_hom,
    carrierStrongCanonicalIso_inv_hom, carrierStrongCanonicalIso_hom_hom,
    strongTransDescentFunctor_map_hom]

/-- Canonical model restriction has the original actual pulled model as each local object. -/
theorem polynomialComparison_obj_eq (A : SheafPolynomialModel X T rank d) (i : cover.I₀) :
    ((fppfPolynomialComparison T rank d cover).obj A).obj i = A.pullback (cover.f i) := by
  exact sheafPolynomialModelsPseudofunctor_map_obj T rank d (cover.f i) A

/-- Each canonical transition endpoint is the actual two-stage pulled model by specified object equalities. -/
theorem polynomialComparison_pullback_obj_eq (A : SheafPolynomialModel X T rank d)
    {Y : Scheme.{u}} (i : cover.I₀) (p : Y ⟶ cover.X i) :
    ((sheafPolynomialModelsPseudofunctor T rank d).map p.op.toLoc).toFunctor.obj
        (((fppfPolynomialComparison T rank d cover).obj A).obj i) =
      (A.pullback (cover.f i)).pullback p := by
  rw [polynomialComparison_obj_eq]
  exact sheafPolynomialModelsPseudofunctor_map_obj T rank d p (A.pullback (cover.f i))

/-- Read the original canonical transition on native endpoints using their proved object equalities. -/
def polynomialComparisonTransition (A : SheafPolynomialModel X T rank d)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    SheafPolynomialHom ((A.pullback (cover.f i)).pullback p) ((A.pullback (cover.f j)).pullback r) :=
  eqToHom (polynomialComparison_pullback_obj_eq T rank d cover A i p).symm ≫
    ((fppfPolynomialComparison T rank d cover).obj A).hom q p r hp hr ≫
      eqToHom (polynomialComparison_pullback_obj_eq T rank d cover A j r)

/-- The strong carrier image is the named original quasi-coherent carrier object. -/
private theorem polynomialCarrierStrongTrans_obj_eq (A : SheafPolynomialModel X T rank d)
    (s : T.signature.SortType) :
    ((polynomialCarrierStrongTrans T rank d s).app (.mk (op X))).toFunctor.obj A =
      (polynomialQuasiCoherentCarrier T rank d X s).obj A := rfl

/-- Transport the generic strong comparison by its proved carrier-object equality, rather than kernel conversion. -/
def polynomialComparisonCarrierIso (A : SheafPolynomialModel X T rank d)
    (s : T.signature.SortType) :
    polynomialCarrierDescentData T rank d cover ((fppfPolynomialComparison T rank d cover).obj A) s ≅
      (fppfModuleComparison cover).obj ((polynomialQuasiCoherentCarrier T rank d X s).obj A) :=
  carrierStrongCanonicalIso (polynomialCarrierStrongTrans T rank d s) cover.f A ≪≫
    (fppfModuleComparison cover).mapIso (eqToIso (polynomialCarrierStrongTrans_obj_eq T rank d A s))

/-- The strong recovering comparison retains the native identity carrier map on each original cover member. -/
theorem polynomialComparisonCarrierIso_hom_hom (A : SheafPolynomialModel X T rank d)
    (s : T.signature.SortType) (i : cover.I₀) :
    ((polynomialComparisonCarrierIso T rank d cover A s).hom.hom i).hom =
      𝟙 ((Scheme.Modules.pullback (cover.f i)).obj (A.str.carrier s)) := by
  simp only [polynomialComparisonCarrierIso, Iso.trans_hom, DescentData.comp_hom,
    carrierStrongCanonicalIso_hom_hom]
  change (𝟙 _ ≫ (Scheme.Modules.pullback (cover.f i)).map (𝟙 (A.str.carrier s))) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]

/-- Its inverse recovers the same actual local carrier through the inverse identity comparison. -/
theorem polynomialComparisonCarrierIso_inv_hom (A : SheafPolynomialModel X T rank d)
    (s : T.signature.SortType) (i : cover.I₀) :
    ((polynomialComparisonCarrierIso T rank d cover A s).inv.hom i).hom =
      𝟙 ((Scheme.Modules.pullback (cover.f i)).obj (A.str.carrier s)) := by
  simp only [polynomialComparisonCarrierIso, Iso.trans_inv, DescentData.comp_hom,
    carrierStrongCanonicalIso_inv_hom]
  change ((Scheme.Modules.pullback (cover.f i)).map (𝟙 (A.str.carrier s)) ≫ 𝟙 _) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

end SHIGURE.PolynomialRealizations
