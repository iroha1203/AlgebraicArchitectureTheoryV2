import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFppfReflection

/-! # Fppf descent of changes along arbitrary fixed interpretations

## Implementation notes

The translated target programs are arbitrary original typed terms, including
local binding and merged sort maps. Their actual total values commute with
test triangles. Module-map faithful flatness therefore reflects the original
translated value graphs without restricting the written interpretation.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SHIGURE.SemanticChanges

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X T n dB}

/-- Every actual sheaf map commutes with a specified triangle of tests. -/
private theorem point_map_over {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) {E F : X.Modules} (H : E ⟶ F)
    (x : ModulePoint E g) :
    modulePointPullbackOver t F (x ≫ (Scheme.Modules.pullback g).map H) =
      modulePointPullbackOver t E x ≫ (Scheme.Modules.pullback g').map H :=
  (SheafNaturalMap.ofModuleHom H).naturality_over t x

/-- Retyping the original assignment by any sort map retains every test
pullback square, even when distinct source sorts have the same target sort. -/
private theorem translatedAssignment_over (i : Interpretation S T)
    (H : SheafPolynomialCarrierMaps i A B) {Γ : List S.signature.SortType}
    {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g)
    (xs : Assignment (fun s => ModulePoint (A.str.carrier s) g) Γ) :
    ((xs.map (H.eval Y g)).mapSorts i.onSort).map
        (fun s => modulePointPullbackOver t (B.str.carrier s)) =
      ((xs.map (fun s => modulePointPullbackOver t (A.str.carrier s))).map
        (H.eval Z g')).mapSorts i.onSort := by
  apply Assignment.ext_mapSorts i.onSort
  intro s a
  simp only [Assignment.map_apply, Assignment.mapSorts_apply]
  exact point_map_over t (H s) (xs a)

/-- In a total signature, the original value graph records exactly the actual total value. -/
private theorem evaluates_iff_totalValue {sig : Signature.{u}} [IsEmpty sig.Partial]
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (M : Structure sig) (xs : Assignment M.carrier Γ) (y : M.carrier s) :
    t.Evaluates M xs y ↔ t.totalValue M xs = y := by
  constructor
  · intro h
    exact Term.evaluates_unique M t xs (Term.evaluates_totalValue M t xs) h
  · intro h
    exact h ▸ Term.evaluates_totalValue M t xs

namespace SheafPolynomialCarrierMaps

/-- Actual equations between a source term and an arbitrary translated target
term reflect from all tests over an fppf cover. No syntactic restriction on
the target term or injectivity of the sort map is imposed. -/
theorem term_equation_of_fppf (i : Interpretation S T)
    (H : SheafPolynomialCarrierMaps i A B) (cover : FppfCover.{u,v} X)
    {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (a : Term S.signature Γ s) (b : Term T.signature (Γ.map i.onSort) (i.onSort s))
    (localEq : ∀ j (Y : Scheme.{u}) (g : Y ⟶ cover.X j) (xs),
      a.totalValue (A.str.toStructure Y (g ≫ cover.f j)) xs ≫
          (Scheme.Modules.pullback (g ≫ cover.f j)).map (H s) =
        b.totalValue (B.str.toStructure Y (g ≫ cover.f j))
          ((xs.map (H.eval Y (g ≫ cover.f j))).mapSorts i.onSort)) :
    ∀ (Y : Scheme.{u}) (g : Y ⟶ X) (xs),
      a.totalValue (A.str.toStructure Y g) xs ≫ (Scheme.Modules.pullback g).map (H s) =
        b.totalValue (B.str.toStructure Y g) ((xs.map (H.eval Y g)).mapSorts i.onSort) := by
  intro Y g xs
  apply modulePoint_eq_of_fppfTestPullbacks cover (B.carrierRank (i.onSort s)).1.quasiCoherent g
  intro j
  let t := fppfPolynomialTestMap cover g j
  rw [point_map_over t (H s), A.str.term_totalValue_test_naturality_over t a xs,
    B.str.term_totalValue_test_naturality_over t b]
  rw [localEq j _ (cover.pullbackHom g j)]
  exact congrArg (b.totalValue _) (translatedAssignment_over i H t xs).symm

end SheafPolynomialCarrierMaps

/-- Local original translated graphs generate all global primitive graph
conditions, using arbitrary target programs of the fixed interpretation. -/
theorem SheafPolynomialPreserves.of_fppf (i : Interpretation S T)
    (H : SheafPolynomialCarrierMaps i A B) (cover : FppfCover.{u,v} X)
    (localPreserves : ∀ j (Y : Scheme.{u}) (g : Y ⟶ cover.X j),
      PrimitivePreserves i (A.toModel Y (g ≫ cover.f j)) (B.toModel Y (g ≫ cover.f j))
        (H.eval Y (g ≫ cover.f j))) : SheafPolynomialPreserves i A B H := by
  intro Y g
  refine {
    total := ?_
    relation := fun r => isEmptyElim r
    partialDomain := fun p => isEmptyElim p
    partialValue := fun p => isEmptyElim p
    quantity := ?_ }
  · intro op xs
    apply (evaluates_iff_totalValue (i.translation.operation (.total op)) _ _ _).2
    symm
    apply SheafPolynomialCarrierMaps.term_equation_of_fppf i H cover
      (Term.app (.total op) (fun v => .var v)) (i.translation.operation (.total op)) ?_ Y g xs
    intro j Z h ys
    exact ((evaluates_iff_totalValue (i.translation.operation (.total op)) _ _ _).1
      ((localPreserves j Z h).total op ys)).symm
  · intro q xs
    apply (evaluates_iff_totalValue (i.translation.operation (.quantity q)) _ _ _).2
    symm
    apply SheafPolynomialCarrierMaps.term_equation_of_fppf i H cover
      (Term.app (.quantity q) (fun v => .var v)) (i.translation.operation (.quantity q)) ?_ Y g xs
    intro j Z h ys
    exact ((evaluates_iff_totalValue (i.translation.operation (.quantity q)) _ _ _).1
      ((localPreserves j Z h).quantity q ys)).symm

namespace SheafPolynomialChange

variable {i : Interpretation S T}

/-- The original carrier sheaf maps determine the entire change and its primitive graph proofs. -/
@[ext] theorem ext {H K : SheafPolynomialChange i A B} (same : H.onSort = K.onSort) : H = K := by
  cases H
  cases K
  cases same
  rfl

/-- Transport a local change through the actual endpoint model pullback
isomorphisms and the actual interpretation pullback functor. -/
def localNativeHom {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : SheafPolynomialChange i (A.pullback f) (B.pullback f))
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    A.toModel Z (g ≫ f) ⟶ i.pullback.obj (B.toModel Z (g ≫ f)) :=
  (A.pullbackTestModelIso f Z g).inv ≫ (L.toPrimitiveChange Z g).comparison.toModelHom ≫
    i.pullback.map (B.pullbackTestModelIso f Z g).hom

/-- The whole transported native arrow reads the original raw carrier maps,
with the composition comparison at the interpretation's actual target sort. -/
theorem localNativeHom_onSort {Y : Scheme.{u}} (f : Y ⟶ X)
    (H : SheafPolynomialCarrierMaps i A B)
    (L : SheafPolynomialChange i (A.pullback f) (B.pullback f))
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
      (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier (i.onSort s)) =
    x ≫ (Scheme.Modules.pullback (g ≫ f)).map (H s)
  rw [← recovers s]
  calc
    _ = (y ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s)) ≫
        (Scheme.Modules.pullback (g ≫ f)).map (H s) := by
      simpa only [Category.assoc] using congrArg (fun k => y ≫ k)
        ((Scheme.Modules.pullbackComp g f).hom.naturality (H s))
    _ = _ := by rw [hy]

/-- Raw global sheaf maps recovering actual local changes satisfy every
original translated primitive graph on every global test scheme. -/
def ofFppfLocal (cover : FppfCover.{u,v} X)
    (H : SheafPolynomialCarrierMaps i A B)
    (L : ∀ j, SheafPolynomialChange i (A.pullback (cover.f j)) (B.pullback (cover.f j)))
    (recovers : ∀ j s, (Scheme.Modules.pullback (cover.f j)).map (H s) = (L j).onSort s) :
    SheafPolynomialChange i A B where
  onSort := H
  preserves := SheafPolynomialPreserves.of_fppf i H cover (by
    intro j Y g
    have h := (PrimitiveModelMap.ofModelHom (localNativeHom (cover.f j) (L j) Y g)).property
    have same := localNativeHom_onSort (cover.f j) H (L j) (recovers j) Y g
    exact same ▸ h)

/-- The constructed whole change retains the independently descended sheaf map at every sort. -/
@[simp] theorem ofFppfLocal_onSort (cover : FppfCover.{u,v} X)
    (H : SheafPolynomialCarrierMaps i A B)
    (L : ∀ j, SheafPolynomialChange i (A.pullback (cover.f j)) (B.pullback (cover.f j)))
    (recovers : ∀ j s, (Scheme.Modules.pullback (cover.f j)).map (H s) = (L j).onSort s) (s) :
    (ofFppfLocal cover H L recovers).onSort s = H s := rfl

/-- Fppf pullback detects equality of whole changes, including all primitive graph proofs. -/
theorem ext_of_fppf (cover : FppfCover.{u,v} X) {H K : SheafPolynomialChange i A B}
    (equal : ∀ j s, (Scheme.Modules.pullback (cover.f j)).map (H.onSort s) =
      (Scheme.Modules.pullback (cover.f j)).map (K.onSort s)) : H = K := by
  apply ext
  funext s
  exact RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
    (A.carrierRank s).1.quasiCoherent (B.carrierRank (i.onSort s)).1.quasiCoherent (fun j => equal j s)

/-- Compatible original carrier squares descend uniquely to a change along
the arbitrary fixed interpretation, with all local carrier maps recovered. -/
theorem existsUnique_of_fppf (cover : FppfCover.{u,v} X)
    (L : ∀ j, SheafPolynomialChange i (A.pullback (cover.f j)) (B.pullback (cover.f j)))
    (compatible : ∀ s {Y : Scheme.{u}} (q : Y ⟶ X) {j k : cover.I₀}
      (p : Y ⟶ cover.X j) (r : Y ⟶ cover.X k)
      (hp : p ≫ cover.f j = q) (hr : r ≫ cover.f k = q),
      (Scheme.Modules.pullback p).map ((L j).onSort s) ≫
          RealizationFamilies.canonicalModuleTransition cover (B.str.carrier (i.onSort s))
            (B.carrierRank (i.onSort s)).1.quasiCoherent q p r hp hr =
        RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
            (A.carrierRank s).1.quasiCoherent q p r hp hr ≫
          (Scheme.Modules.pullback r).map ((L k).onSort s)) :
    ∃! H : SheafPolynomialChange i A B,
      ∀ j s, (Scheme.Modules.pullback (cover.f j)).map (H.onSort s) = (L j).onSort s := by
  have existsMap (s) : ∃ a : A.str.carrier s ⟶ B.str.carrier (i.onSort s),
      ∀ j, (Scheme.Modules.pullback (cover.f j)).map a = (L j).onSort s :=
    RealizationFamilies.exists_moduleMap_of_fppf_compatible cover
      (A.carrierRank s).1.quasiCoherent (B.carrierRank (i.onSort s)).1.quasiCoherent
      (fun j => (L j).onSort s) (compatible s)
  choose H hH using existsMap
  let descended := ofFppfLocal cover H L (fun j s => hH s j)
  have recovery (j s) :
      (Scheme.Modules.pullback (cover.f j)).map (descended.onSort s) = (L j).onSort s := hH s j
  refine ⟨descended, recovery, ?_⟩
  intro K hK
  exact ext_of_fppf cover (fun j s => (hK j s).trans (recovery j s).symm)

/-- Every actual native model arrow is recovered from the transported
original local change on all tests, retaining both endpoint model isomorphisms. -/
theorem toModelHom_eq_localNativeHom (H : SheafPolynomialChange i A B)
    {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : SheafPolynomialChange i (A.pullback f) (B.pullback f))
    (recovers : ∀ s, (Scheme.Modules.pullback f).map (H.onSort s) = L.onSort s)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    (H.toPrimitiveChange Z (g ≫ f)).comparison.toModelHom = localNativeHom f L Z g := by
  apply Model.hom_ext
  intro s x
  exact (congrFun (congrFun (localNativeHom_onSort f H.onSort L recovers Z g) s) x).symm

/-- Reading a descended change restores the entire transported primitive
change, including its original endpoint models and every translated graph. -/
theorem toPrimitiveChange_recovery (H : SheafPolynomialChange i A B)
    {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : SheafPolynomialChange i (A.pullback f) (B.pullback f))
    (recovers : ∀ s, (Scheme.Modules.pullback f).map (H.onSort s) = L.onSort s)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    H.toPrimitiveChange Z (g ≫ f) =
      ⟨A.toModel Z (g ≫ f), B.toModel Z (g ≫ f),
        PrimitiveModelMap.ofModelHom (localNativeHom f L Z g)⟩ := by
  apply congrArg (fun c : PrimitiveModelMap i (A.toModel Z (g ≫ f)) (B.toModel Z (g ≫ f)) =>
    (⟨A.toModel Z (g ≫ f), B.toModel Z (g ≫ f), c⟩ : PrimitiveChange i))
  apply PrimitiveModelMap.ext
  intro s x
  exact (congrFun (congrFun (localNativeHom_onSort f H.onSort L recovers Z g) s) x).symm

/-- The original specified identifications with a shared sheaf force the
descended shared map to be their identity comparison, without any equality
assumption on the declared rank labels of its two endpoints. -/
theorem shared_map_eq_of_fppf (cover : FppfCover.{u,v} X)
    (H : SheafPolynomialChange i A B)
    (L : ∀ j, SheafPolynomialChange i (A.pullback (cover.f j)) (B.pullback (cover.f j)))
    (recovers : ∀ j s, (Scheme.Modules.pullback (cover.f j)).map (H.onSort s) = (L j).onSort s)
    (s : S.signature.SortType) (E : X.Modules)
    (sourceIdentification : A.str.carrier s ≅ E)
    (targetIdentification : B.str.carrier (i.onSort s) ≅ E)
    (localFixed : ∀ j, (L j).onSort s =
      (Scheme.Modules.pullback (cover.f j)).map
        (sourceIdentification.hom ≫ targetIdentification.inv)) :
    H.onSort s = sourceIdentification.hom ≫ targetIdentification.inv := by
  apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
    (A.carrierRank s).1.quasiCoherent (B.carrierRank (i.onSort s)).1.quasiCoherent
  intro j
  exact (recovers j s).trans (localFixed j)

end SheafPolynomialChange
end SHIGURE.PolynomialRealizations
