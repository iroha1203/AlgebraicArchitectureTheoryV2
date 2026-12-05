import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFppfReflection

/-! # Effective descent of all arrows between specified polynomial sheaf models

## Implementation notes

The local arrows satisfy the ordinary canonical module transition squares.
Part II descends each actual carrier map. The local native model arrows,
transported through the actual model pullback comparisons, generate primitive
preservation. Equality of output module points then reflects these equations
on every test. No effectivity or primitive-preservation certificate is input.
The endpoints retain independent ranks and degree bounds throughout.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X : Scheme.{u}}

/-- The original sheaf map commutes with every specified triangle of tests. -/
private theorem point_map_over {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) {E F : X.Modules} (H : E ⟶ F)
    (x : ModulePoint E g) :
    modulePointPullbackOver t F (x ≫ (Scheme.Modules.pullback g).map H) =
      modulePointPullbackOver t E x ≫ (Scheme.Modules.pullback g').map H :=
  (SheafNaturalMap.ofModuleHom H).naturality_over t x

/-- Every original typed position satisfies the same test triangle square. -/
private theorem assignment_map_over {S : Type u} {E F : S → X.Modules}
    (H : ∀ s, E s ⟶ F s) {Γ : List S} {Y Z : Scheme.{u}}
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (xs : Assignment (fun s => ModulePoint (E s) g) Γ) :
    (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (H s))).map
        (fun s => modulePointPullbackOver t (F s)) =
      (xs.map (fun s => modulePointPullbackOver t (E s))).map
        (fun s x => x ≫ (Scheme.Modules.pullback g').map (H s)) := by
  apply Assignment.ext
  intro s a
  exact point_map_over t (H s) (xs a)

/-- Reflect an operation-preservation equation from all tests over cover
members. Operation naturality is proved independently before this helper is used. -/
private theorem preservation_of_fppf {S : Type u} (cover : FppfCover.{u,v} X)
    (E F : S → X.Modules) {Γ : List S} {s : S}
    (hF : IsQuasiCoherentModule (F s)) (H : ∀ s, E s ⟶ F s)
    (aOp : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Assignment (fun s => ModulePoint (E s) g) Γ → ModulePoint (E s) g)
    (bOp : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Assignment (fun s => ModulePoint (F s) g) Γ → ModulePoint (F s) g)
    (ha : ∀ {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
      (t : Over.mk g' ⟶ Over.mk g) (xs),
      modulePointPullbackOver t (E s) (aOp Y g xs) =
        aOp Z g' (xs.map (fun s => modulePointPullbackOver t (E s))))
    (hb : ∀ {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
      (t : Over.mk g' ⟶ Over.mk g) (xs),
      modulePointPullbackOver t (F s) (bOp Y g xs) =
        bOp Z g' (xs.map (fun s => modulePointPullbackOver t (F s))))
    (localEq : ∀ i (Y : Scheme.{u}) (g : Y ⟶ cover.X i) (xs),
      aOp Y (g ≫ cover.f i) xs ≫ (Scheme.Modules.pullback (g ≫ cover.f i)).map (H s) =
        bOp Y (g ≫ cover.f i)
          (xs.map (fun s x => x ≫ (Scheme.Modules.pullback (g ≫ cover.f i)).map (H s)))) :
    ∀ (Y : Scheme.{u}) (g : Y ⟶ X) (xs),
      aOp Y g xs ≫ (Scheme.Modules.pullback g).map (H s) =
        bOp Y g (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (H s))) := by
  intro Y g xs
  apply modulePoint_eq_of_fppfTestPullbacks cover hF g
  intro i
  let t := fppfPolynomialTestMap cover g i
  rw [point_map_over t (H s), ha t xs, hb t]
  rw [localEq i _ (cover.pullbackHom g i)]
  exact congrArg (bOp _ _) (assignment_map_over H t xs).symm

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {aRank bRank : T.signature.SortType → ℕ}
  {aBounds bBounds : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X T aRank aBounds} {B : SheafPolynomialModel X T bRank bBounds}

/-- Total primitives retain the original equality comparison for any test triangle. -/
private theorem total_over (A : SheafPolynomialStructure X T.signature)
    {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (op : T.signature.Total) (xs) :
    modulePointPullbackOver t (A.carrier (T.signature.totalArity op).output)
        ((A.toStructure Y g).total op xs) =
      (A.toStructure Z g').total op
        (xs.map (fun s => modulePointPullbackOver t (A.carrier s))) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change Z ⟶ Y at f
  change f ≫ g = g' at hf
  subst g'
  simpa only [modulePointPullbackOver, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, CategoryTheory.Category.comp_id] using
    A.total_test_naturality g f op xs

/-- Marked quantities retain their declared output sort on every test triangle. -/
private theorem quantity_over (A : SheafPolynomialStructure X T.signature)
    {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (q : T.signature.Quantity) (xs) :
    modulePointPullbackOver t (A.carrier (T.signature.quantityArity q).output)
        ((A.toStructure Y g).quantity q xs) =
      (A.toStructure Z g').quantity q
        (xs.map (fun s => modulePointPullbackOver t (A.carrier s))) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change Z ⟶ Y at f
  change f ≫ g = g' at hf
  subst g'
  simpa only [modulePointPullbackOver, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, CategoryTheory.Category.comp_id] using
    A.quantity_test_naturality g f q xs

/-- Local model arrows give native arrows between the original composite-test models. -/
private def localNativeHom {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : SheafPolynomialHom (A.pullback f) (B.pullback f))
    (Z : Scheme.{u}) (g : Z ⟶ Y) : A.toModel Z (g ≫ f) ⟶ B.toModel Z (g ≫ f) :=
  (A.pullbackTestModelIso f Z g).inv ≫ L.toNativeModelHom Z g ≫
    (B.pullbackTestModelIso f Z g).hom

/-- The transported local arrow reads exactly the descended raw sheaf maps;
the whole native composition comparison is retained before cancelling it. -/
private theorem localNativeHom_onSort {Y : Scheme.{u}} (f : Y ⟶ X)
    (H : SheafPolynomialCarrierMaps (Interpretation.identity T) A B)
    (L : SheafPolynomialHom (A.pullback f) (B.pullback f))
    (recovers : ∀ s, (Scheme.Modules.pullback f).map (H s) = L.onSort s)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    (localNativeHom f L Z g).hom.onSort = H.eval Z (g ≫ f) := by
  funext s x
  let y := (A.pullbackTestModelIso f Z g).inv.hom.onSort s x
  have hy : y ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) = x := by
    change (A.pullbackTestModelIso f Z g).hom.hom.onSort s y = x
    have h := congrArg (fun k : A.toModel Z (g ≫ f) ⟶ A.toModel Z (g ≫ f) =>
      k.hom.onSort s x) (A.pullbackTestModelIso f Z g).inv_hom_id
    simpa only [Model.comp_apply, Model.id_apply] using h
  change (y ≫ (Scheme.Modules.pullback g).map (L.onSort s)) ≫
      (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier s) =
    x ≫ (Scheme.Modules.pullback (g ≫ f)).map (H s)
  rw [← recovers s]
  calc
    _ = (y ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s)) ≫
        (Scheme.Modules.pullback (g ≫ f)).map (H s) := by
      simpa only [Category.assoc] using congrArg (fun k => y ≫ k)
        ((Scheme.Modules.pullbackComp g f).hom.naturality (H s))
    _ = _ := by rw [hy]

namespace SheafPolynomialHom

/-- Recover primitive preservation from actual local model arrows whose sheaf
components are the pullbacks of the independently given raw maps. -/
def ofFppfLocal (cover : FppfCover.{u,v} X)
    (H : SheafPolynomialCarrierMaps (Interpretation.identity T) A B)
    (L : ∀ i, SheafPolynomialHom (A.pullback (cover.f i)) (B.pullback (cover.f i)))
    (recovers : ∀ i s, (Scheme.Modules.pullback (cover.f i)).map (H s) = (L i).onSort s) :
    SheafPolynomialHom A B where
  onSort := H
  total_comm Y g op xs := by
    apply preservation_of_fppf cover A.str.carrier B.str.carrier
      (B.carrierRank _).1.quasiCoherent H
      (fun Y g => (A.str.toStructure Y g).total op)
      (fun Y g => (B.str.toStructure Y g).total op)
      (fun t xs => total_over A.str t op xs) (fun t xs => total_over B.str t op xs) ?_ Y g xs
    intro i Z h ys
    have hp := (localNativeHom (cover.f i) (L i) Z h).hom.total_comm op ys
    rw [localNativeHom_onSort (cover.f i) H (L i) (recovers i) Z h] at hp
    exact hp
  quantity_comm Y g q xs := by
    apply preservation_of_fppf cover A.str.carrier B.str.carrier
      (B.carrierRank _).1.quasiCoherent H
      (fun Y g => (A.str.toStructure Y g).quantity q)
      (fun Y g => (B.str.toStructure Y g).quantity q)
      (fun t xs => quantity_over A.str t q xs) (fun t xs => quantity_over B.str t q xs) ?_ Y g xs
    intro i Z h ys
    have hp := (localNativeHom (cover.f i) (L i) Z h).hom.quantity_comm q ys
    rw [localNativeHom_onSort (cover.f i) H (L i) (recovers i) Z h] at hp
    exact hp

/-- The constructed global arrow retains the whole independently supplied sheaf component. -/
@[simp] theorem ofFppfLocal_onSort (cover : FppfCover.{u,v} X)
    (H : SheafPolynomialCarrierMaps (Interpretation.identity T) A B)
    (L : ∀ i, SheafPolynomialHom (A.pullback (cover.f i)) (B.pullback (cover.f i)))
    (recovers : ∀ i s, (Scheme.Modules.pullback (cover.f i)).map (H s) = (L i).onSort s) (s) :
    (ofFppfLocal cover H L recovers).onSort s = H s := rfl

/-- Equality of all pulled arrows reflects equality of the complete global arrow. -/
theorem ext_of_fppf (cover : FppfCover.{u,v} X) {H K : SheafPolynomialHom A B}
    (equal : ∀ i, H.pullback (cover.f i) = K.pullback (cover.f i)) : H = K := by
  apply ext
  funext s
  apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
    (A.carrierRank s).1.quasiCoherent (B.carrierRank s).1.quasiCoherent
  intro i
  exact congrArg (fun L => L.onSort s) (equal i)

/-- Ordinary compatible local module-sheaf squares descend uniquely to a whole
polynomial model arrow, including all noninvertible and rectangular maps. -/
theorem existsUnique_of_fppf (cover : FppfCover.{u,v} X)
    (L : ∀ i, SheafPolynomialHom (A.pullback (cover.f i)) (B.pullback (cover.f i)))
    (compatible : ∀ s {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map ((L i).onSort s) ≫
          RealizationFamilies.canonicalModuleTransition cover (B.str.carrier s)
            (B.carrierRank s).1.quasiCoherent q p r hp hr =
        RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
            (A.carrierRank s).1.quasiCoherent q p r hp hr ≫
          (Scheme.Modules.pullback r).map ((L j).onSort s)) :
    ∃! H : SheafPolynomialHom A B, ∀ i, H.pullback (cover.f i) = L i := by
  have existsMap (s) : ∃ a : A.str.carrier s ⟶ B.str.carrier s,
      ∀ i, (Scheme.Modules.pullback (cover.f i)).map a = (L i).onSort s :=
    RealizationFamilies.exists_moduleMap_of_fppf_compatible cover
      (A.carrierRank s).1.quasiCoherent (B.carrierRank s).1.quasiCoherent
      (fun i => (L i).onSort s) (compatible s)
  choose H hH using existsMap
  let global := ofFppfLocal cover H L (fun i s => hH s i)
  have recovery (i) : global.pullback (cover.f i) = L i := by
    apply ext
    funext s
    exact hH s i
  refine ⟨global, recovery, ?_⟩
  intro K hK
  exact ext_of_fppf cover (fun i => (hK i).trans (recovery i).symm)

end SheafPolynomialHom
end SHIGURE.PolynomialRealizations
