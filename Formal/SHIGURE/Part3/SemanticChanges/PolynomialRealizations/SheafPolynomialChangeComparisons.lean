import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeDescent
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalComparisonIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalComparisonPointwise
import Formal.SHIGURE.Part2.Schemes.AffineQuasiCoherentFiber

/-! # Whole comparisons at independently specified polynomial endpoints

## Implementation notes

Endpoint data consists of actual carrier sheaf isomorphisms and the original
translated primitive conditions. Actual native model isomorphisms are built
from this data, and arbitrary native isomorphisms with the specified sheaf
readout are recovered in the opposite direction. Quotient representatives
are compared through the existing actual model pullback functor.
Only comparisons between already given global endpoints are treated here;
the construction supplies the Hom and iso part used after object descent.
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

/-- Independent original sheaf isomorphisms preserving the written primitive
translation; neither a native model isomorphism nor its recovery is input. -/
structure SheafPolynomialEndpointIso (a : Interpretation S T)
    (A : SheafPolynomialModel X S m dA) (B : SheafPolynomialModel X T n dB) where
  /-- The actual isomorphism at every original source sort. -/
  onSort : ∀ s, A.str.carrier s ≅ B.str.carrier (a.onSort s)
  /-- The original translated primitive graphs on all original tests. -/
  preserves : SheafPolynomialPreserves a A B (fun s => (onSort s).hom)

namespace SheafPolynomialEndpointIso
variable {a : Interpretation S T}

/-- The complete original sheaf isomorphisms determine all endpoint data. -/
@[ext] theorem ext {c e : SheafPolynomialEndpointIso a A B} (h : c.onSort = e.onSort) : c = e := by
  cases c
  cases e
  cases h
  rfl

/-- Read the independent endpoint data as an actual arbitrary-interpretation change. -/
def toChange (c : SheafPolynomialEndpointIso a A B) : SheafPolynomialChange a A B :=
  ⟨fun s => (c.onSort s).hom, c.preserves⟩

/-- An actual sheaf isomorphism gives a bijection on the module points of every test. -/
private def pointIso {E F : X.Modules} (e : E ≅ F)
    {Y : Scheme.{u}} (g : Y ⟶ X) : ModulePoint E g ≃ ModulePoint F g where
  toFun x := x ≫ (Scheme.Modules.pullback g).map e.hom
  invFun x := x ≫ (Scheme.Modules.pullback g).map e.inv
  left_inv x := by
    change (x ≫ (Scheme.Modules.pullback g).map e.hom) ≫
      (Scheme.Modules.pullback g).map e.inv = x
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  right_inv x := by
    change (x ≫ (Scheme.Modules.pullback g).map e.inv) ≫
      (Scheme.Modules.pullback g).map e.hom = x
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- Primitive preservation and the original sheaf isomorphisms construct
the entire actual native model isomorphism, including its inverse arrow. -/
def toNativeModelIso (c : SheafPolynomialEndpointIso a A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) : A.toModel Y g ≅ a.pullback.obj (B.toModel Y g) :=
  ObjectProperty.isoMk _
    ((c.toChange.toPrimitiveChange Y g).comparison.toModelHom.hom.iso_of_bijective_reflects
      (fun s => (pointIso (c.onSort s) g).bijective)
      (fun r => isEmptyElim r) (fun p => isEmptyElim p))

/-- The native forward arrow retains the whole original pulled-back sheaf map. -/
@[simp] theorem toNativeModelIso_hom_apply (c : SheafPolynomialEndpointIso a A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) (s) (x) :
    (c.toNativeModelIso Y g).hom.hom.onSort s x =
      x ≫ (Scheme.Modules.pullback g).map (c.onSort s).hom := rfl

/-- Native endpoint isomorphisms with their original sheaf-linear readout,
specified independently of the primitive presentation. -/
def NativeData (a : Interpretation S T)
    (A : SheafPolynomialModel X S m dA) (B : SheafPolynomialModel X T n dB) :=
  Σ c : (∀ s, A.str.carrier s ≅ B.str.carrier (a.onSort s)),
    {e : ∀ (Y : Scheme.{u}) (g : Y ⟶ X), A.toModel Y g ≅ a.pullback.obj (B.toModel Y g) //
      ∀ Y g s x, (e Y g).hom.hom.onSort s x =
        x ≫ (Scheme.Modules.pullback g).map (c s).hom}

/-- Retain all original sheaf components and the whole native isomorphism on every test. -/
def toNativeData (c : SheafPolynomialEndpointIso a A B) : NativeData a A B :=
  ⟨c.onSort, c.toNativeModelIso, fun _ _ _ _ => rfl⟩

/-- Arbitrary native endpoint isomorphisms with the original sheaf readout
recover the original translated graphs, rather than assuming preservation. -/
def ofNativeData (D : NativeData a A B) : SheafPolynomialEndpointIso a A B where
  onSort := D.1
  preserves Y g := by
    have h := (PrimitiveModelMap.ofModelHom (D.2.val Y g).hom).property
    have same : (D.2.val Y g).hom.hom.onSort =
        SheafPolynomialCarrierMaps.eval (fun s => (D.1 s).hom) Y g := by
      funext s x
      exact D.2.property Y g s x
    exact same ▸ h

/-- Native recovery retains every original whole sheaf isomorphism. -/
@[simp] theorem ofNativeData_toNativeData (c : SheafPolynomialEndpointIso a A B) :
    ofNativeData c.toNativeData = c := by
  apply ext
  rfl

/-- Every independently supplied native model isomorphism is recovered as a
whole isomorphism; its inverse is included by native isomorphism extensionality. -/
@[simp] theorem toNativeData_ofNativeData (D : NativeData a A B) :
    (ofNativeData D).toNativeData = D := by
  rcases D with ⟨c, e, he⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Subtype.ext
  funext Y g
  apply Iso.ext
  apply Model.hom_ext
  intro s x
  exact (he Y g s x).symm

/-- The complete original endpoint data classify all native model isomorphisms
with those original module-sheaf components, in both whole directions. -/
def nativeDataEquiv : SheafPolynomialEndpointIso a A B ≃ NativeData a A B where
  toFun := toNativeData
  invFun := ofNativeData
  left_inv := ofNativeData_toNativeData
  right_inv := toNativeData_ofNativeData

end SheafPolynomialEndpointIso

omit [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] in
/-- Choose a representative of the actual quotient theory arrow without
restricting that arrow or its sort map. -/
def polynomialTheoryRepresentative (f : S ⟶ T) : Interpretation S T :=
  Classical.choose (Quotient.exists_rep f)

omit [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] in
/-- The chosen representative is exactly the original quotient theory arrow. -/
theorem polynomialTheoryRepresentative_arrow (f : S ⟶ T) :
    Theory.ofInterpretation (polynomialTheoryRepresentative f) = f :=
  Classical.choose_spec (Quotient.exists_rep f)

omit [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] in
/-- Any representative, not just the chosen one, recovers the same actual
quotient pullback through the owning model-semantics API. -/
theorem polynomialRepresentativeModelEq (f : S ⟶ T) (a : Interpretation S T)
    (h : Theory.ofInterpretation a = f) (M : Model T) :
    a.pullback.obj M = (Theory.modelPullback f).obj M :=
  (congrArg (fun F : Model T ⥤ Model S => F.obj M)
    (Theory.modelPullback_ofInterpretation a)).symm.trans
      (congrArg (fun q => (Theory.modelPullback q).obj M) h)

namespace SheafPolynomialEndpointIso
variable {a : Interpretation S T}

/-- Evaluate at the original quotient theory arrow, retaining the exact
representative comparison rather than replacing its native state. -/
def toTheoryNativeIso (c : SheafPolynomialEndpointIso a A B)
    (f : S ⟶ T) (h : Theory.ofInterpretation a = f)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    A.toModel Y g ≅ (Theory.modelPullback f).obj (B.toModel Y g) :=
  c.toNativeModelIso Y g ≪≫ eqToIso (polynomialRepresentativeModelEq f a h (B.toModel Y g))

/-- Returning along the actual quotient comparison restores the whole
native isomorphism for every representative of the theory arrow. -/
theorem toTheoryNativeIso_representative (c : SheafPolynomialEndpointIso a A B)
    (f : S ⟶ T) (h : Theory.ofInterpretation a = f)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    c.toTheoryNativeIso f h Y g ≪≫
      (eqToIso (polynomialRepresentativeModelEq f a h (B.toModel Y g))).symm =
        c.toNativeModelIso Y g := by
  simp only [toTheoryNativeIso, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end SheafPolynomialEndpointIso

namespace SheafPolynomialEndpointIso
variable {a : Interpretation S T}

/-- The entire native inverse arrow reads the inverse of the original
sheaf isomorphism, with no selected inverse model map in the input. -/
theorem toNativeModelIso_inv_apply (c : SheafPolynomialEndpointIso a A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) (s) (x) :
    (c.toNativeModelIso Y g).inv.hom.onSort s x =
      x ≫ (Scheme.Modules.pullback g).map (c.onSort s).inv := by
  apply (pointIso (c.onSort s) g).injective
  change (c.toNativeModelIso Y g).inv.hom.onSort s x ≫
      (Scheme.Modules.pullback g).map (c.onSort s).hom =
    (x ≫ (Scheme.Modules.pullback g).map (c.onSort s).inv) ≫
      (Scheme.Modules.pullback g).map (c.onSort s).hom
  have h := congrArg (fun k : a.pullback.obj (B.toModel Y g) ⟶ a.pullback.obj (B.toModel Y g) =>
    k.hom.onSort s x) (c.toNativeModelIso Y g).inv_hom_id
  have point : (c.toNativeModelIso Y g).inv.hom.onSort s x ≫
      (Scheme.Modules.pullback g).map (c.onSort s).hom = x := by
    simpa only [Model.comp_apply, Model.id_apply, toNativeModelIso_hom_apply] using h
  rw [point, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Inverting a square of actual isomorphisms gives its whole inverse square. -/
private theorem inverse_square {C : Type*} [Category* C] {P Q R U : C}
    (b : P ≅ Q) (c : R ≅ U) (p : P ⟶ R) (q : Q ⟶ U)
    (h : b.hom ≫ q = p ≫ c.hom) : b.inv ≫ p = q ≫ c.inv := by
  apply (cancel_mono c.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, Iso.inv_hom_id_assoc]

/-- Compatible local endpoint isomorphisms descend uniquely at already
specified global endpoints. Both forward and inverse actual sheaf maps are
descended through Part II, and the inverse laws are reflected faithfully. -/
theorem existsUnique_of_fppf (a : Interpretation S T) (cover : FppfCover.{u,v} X)
    (L : ∀ j, SheafPolynomialEndpointIso a (A.pullback (cover.f j)) (B.pullback (cover.f j)))
    (compatible : ∀ s {Y : Scheme.{u}} (q : Y ⟶ X) {j k : cover.I₀}
      (p : Y ⟶ cover.X j) (r : Y ⟶ cover.X k)
      (hp : p ≫ cover.f j = q) (hr : r ≫ cover.f k = q),
      (Scheme.Modules.pullback p).map ((L j).onSort s).hom ≫
          RealizationFamilies.canonicalModuleTransition cover (B.str.carrier (a.onSort s))
            (B.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
        RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
            (A.carrierRank s).1.quasiCoherent q p r hp hr ≫
          (Scheme.Modules.pullback r).map ((L k).onSort s).hom) :
    ∃! c : SheafPolynomialEndpointIso a A B,
      ∀ j s, (Scheme.Modules.pullback (cover.f j)).mapIso (c.onSort s) = (L j).onSort s := by
  obtain ⟨H, hH, _⟩ := SheafPolynomialChange.existsUnique_of_fppf cover
    (fun j => (L j).toChange) compatible
  have inverseCompatible (s) {Y : Scheme.{u}} (q : Y ⟶ X) {j k : cover.I₀}
      (p : Y ⟶ cover.X j) (r : Y ⟶ cover.X k)
      (hp : p ≫ cover.f j = q) (hr : r ≫ cover.f k = q) :
      (Scheme.Modules.pullback p).map ((L j).onSort s).inv ≫
          RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
            (A.carrierRank s).1.quasiCoherent q p r hp hr =
        RealizationFamilies.canonicalModuleTransition cover (B.str.carrier (a.onSort s))
            (B.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr ≫
          (Scheme.Modules.pullback r).map ((L k).onSort s).inv :=
    inverse_square ((Scheme.Modules.pullback p).mapIso ((L j).onSort s))
      ((Scheme.Modules.pullback r).mapIso ((L k).onSort s)) _ _ (compatible s q p r hp hr)
  have existsInv (s) : ∃ b : B.str.carrier (a.onSort s) ⟶ A.str.carrier s,
      ∀ j, (Scheme.Modules.pullback (cover.f j)).map b = ((L j).onSort s).inv :=
    RealizationFamilies.exists_moduleMap_of_fppf_compatible cover
      (B.carrierRank (a.onSort s)).1.quasiCoherent (A.carrierRank s).1.quasiCoherent
      (fun j => ((L j).onSort s).inv) (inverseCompatible s)
  choose b hb using existsInv
  have hom_inv (s) : H.onSort s ≫ b s = 𝟙 _ := by
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
      (A.carrierRank s).1.quasiCoherent (A.carrierRank s).1.quasiCoherent
    intro j
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hH j s, hb s j]
    exact ((L j).onSort s).hom_inv_id
  have inv_hom (s) : b s ≫ H.onSort s = 𝟙 _ := by
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
      (B.carrierRank (a.onSort s)).1.quasiCoherent (B.carrierRank (a.onSort s)).1.quasiCoherent
    intro j
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hH j s, hb s j]
    exact ((L j).onSort s).inv_hom_id
  let c : SheafPolynomialEndpointIso a A B :=
    ⟨fun s => ⟨H.onSort s, b s, hom_inv s, inv_hom s⟩, H.preserves⟩
  have recovery (j s) : (Scheme.Modules.pullback (cover.f j)).mapIso (c.onSort s) = (L j).onSort s := by
    apply Iso.ext
    exact hH j s
  refine ⟨c, recovery, ?_⟩
  intro e he
  apply ext
  funext s
  apply Iso.ext
  apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
    (A.carrierRank s).1.quasiCoherent (B.carrierRank (a.onSort s)).1.quasiCoherent
  intro j
  exact (congrArg Iso.hom (he j s)).trans (congrArg Iso.hom (recovery j s)).symm

end SheafPolynomialEndpointIso

section FourEndpoints

variable {S' T' : Theory.{u}}
  [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
  [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
  {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
  {dA' : SheafPolynomialDegreeBounds S'.signature} {dB' : SheafPolynomialDegreeBounds T'.signature}
  {A' : SheafPolynomialModel X S' m' dA'} {B' : SheafPolynomialModel X T' n' dB'}
  {a : Interpretation S S'} {b : Interpretation T T'}
  {i : Interpretation S T} {j : Interpretation S' T'}

/-- The two original sheaf endpoint comparisons evaluate to the existing
literal four-isomorphism data, retaining both original theory isomorphisms. -/
def polynomialComparisonTestData (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    SetTotalComparisonData (TotalModel.ofModel S (A.toModel Y g)) (TotalModel.ofModel T (B.toModel Y g))
      (TotalModel.ofModel S' (A'.toModel Y g)) (TotalModel.ofModel T' (B'.toModel Y g)) :=
  ⟨α, β, c.1.toTheoryNativeIso α.hom ha Y g, c.2.toTheoryNativeIso β.hom hb Y g⟩

/-- Whole sheaf-linear comparisons use the existing actual κ-state equation
and the original theory square. No second comparison category is introduced. -/
def SheafPolynomialChangeComparison (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B')
    (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j) :=
  {c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B' //
    ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      (polynomialComparisonTestData α β ha hb c Y g).StateSquare
        (H.toPrimitiveChange Y g).comparison.toTotalHom
        (K.toPrimitiveChange Y g).comparison.toTotalHom q}

namespace SheafPolynomialChangeComparison

variable {α : S ≅ S'} {β : T ≅ T'}
  {ha : Theory.ofInterpretation a = α.hom} {hb : Theory.ofInterpretation b = β.hom}
  {H : SheafPolynomialChange i A B} {K : SheafPolynomialChange j A' B'}
  {q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j}

/-- Whole endpoint data determine a comparison, since its original state square is a proposition. -/
@[ext] theorem ext {c e : SheafPolynomialChangeComparison α β ha hb H K q}
    (same : c.val = e.val) : c = e := Subtype.ext same

/-- Evaluation retains the original α, β, q and both actual κ-transports
inside the already proved native total-comparison API. -/
def eval (c : SheafPolynomialChangeComparison α β ha hb H K q)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    SetTotalComparison (H.toPrimitiveChange Y g).comparison.toTotalHom
      (K.toPrimitiveChange Y g).comparison.toTotalHom :=
  ⟨polynomialComparisonTestData α β ha hb c.val Y g, q, c.property Y g⟩

/-- The existing all-comparison classification constructs the whole native arrow isomorphism. -/
def toArrowIso (c : SheafPolynomialChangeComparison α β ha hb H K q)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    Arrow.mk (H.toPrimitiveChange Y g).comparison.toTotalHom ≅
      Arrow.mk (K.toPrimitiveChange Y g).comparison.toTotalHom :=
  (setTotalComparisonArrowIsoEquiv _ _) (c.eval Y g)

/-- Independently given native whole comparisons retain their original
sheaf endpoint data through the existing reverse comparison classification. -/
def NativeData (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B') :=
  Σ c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B',
    {e : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Arrow.mk (H.toPrimitiveChange Y g).comparison.toTotalHom ≅
        Arrow.mk (K.toPrimitiveChange Y g).comparison.toTotalHom //
      ∀ Y g, ((setTotalComparisonArrowIsoEquiv _ _).symm (e Y g)).val =
        polynomialComparisonTestData α β ha hb c Y g}

/-- Forward evaluation keeps the original endpoint pair and every whole native comparison. -/
def toNativeData (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    NativeData α β ha hb H K :=
  ⟨c.val, c.toArrowIso, fun Y g => congrArg Subtype.val
    ((setTotalComparisonArrowIsoEquiv _ _).symm_apply_apply (c.eval Y g))⟩

/-- Reverse evaluation recovers the original state equation with the given
q; equality proofs of the same theory square carry no additional choice. -/
def ofNativeData (D : NativeData α β ha hb H K) :
    SheafPolynomialChangeComparison α β ha hb H K q := by
  refine ⟨D.1, ?_⟩
  intro Y g
  have h := ((setTotalComparisonArrowIsoEquiv _ _).symm (D.2.val Y g)).property
  rw [D.2.property Y g] at h
  rcases h with ⟨q', state⟩
  exact state

/-- The complete original pair of sheaf endpoint comparisons survives both directions. -/
@[simp] theorem ofNativeData_toNativeData (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    ofNativeData c.toNativeData = c := by
  apply ext
  rfl

/-- Every original native comparison is recovered as a whole isomorphism,
including its whole inverse, rather than only its forward carrier values. -/
@[simp] theorem toNativeData_ofNativeData (D : NativeData α β ha hb H K) :
    (ofNativeData (q := q) D).toNativeData = D := by
  rcases D with ⟨c, e, he⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Subtype.ext
  funext Y g
  apply (setTotalComparisonArrowIsoEquiv _ _).symm.injective
  dsimp only [toNativeData, toArrowIso]
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  exact (he Y g).symm

/-- The whole comparison classification consumes the existing generic and
actual total-comparison equivalences without rebuilding their categories. -/
def nativeDataEquiv : SheafPolynomialChangeComparison α β ha hb H K q ≃
    NativeData α β ha hb H K where
  toFun := toNativeData
  invFun := ofNativeData
  left_inv := ofNativeData_toNativeData
  right_inv := toNativeData_ofNativeData

/-- The original source theory arrow is the source theory value of the whole native comparison. -/
theorem toArrowIso_sourceTheory (c : SheafPolynomialChangeComparison α β ha hb H K q)
    (Y : Scheme.{u}) (g : Y ⟶ X) : (c.toArrowIso Y g).hom.left.base = α.hom := rfl

/-- The independent original target theory arrow is also retained exactly. -/
theorem toArrowIso_targetTheory (c : SheafPolynomialChangeComparison α β ha hb H K q)
    (Y : Scheme.{u}) (g : Y ⟶ X) : (c.toArrowIso Y g).hom.right.base = β.hom := rfl

/-- Reverse native classification recovers both original whole model endpoint isomorphisms. -/
theorem toArrowIso_endpointData (c : SheafPolynomialChangeComparison α β ha hb H K q)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    ((setTotalComparisonArrowIsoEquiv _ _).symm (c.toArrowIso Y g)).val =
      polynomialComparisonTestData α β ha hb c.val Y g :=
  congrArg Subtype.val ((setTotalComparisonArrowIsoEquiv _ _).symm_apply_apply (c.eval Y g))

/-- The same whole inverse comparison is recovered by the native classification. -/
theorem nativeDataEquiv_inverse_readout (D : NativeData α β ha hb H K)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    (((nativeDataEquiv (q := q)).symm D).toArrowIso Y g).inv = (D.2.val Y g).inv := by
  have h := congrArg (fun Z : NativeData α β ha hb H K => (Z.2.val Y g).inv)
    ((nativeDataEquiv (q := q)).apply_symm_apply D)
  exact h

end SheafPolynomialChangeComparison
end FourEndpoints

open Opposite TopologicalSpace
open Scheme.Modules

/-- Affine unit-module points detect an actual map from a quasi-coherent
module. The canonical tilde counit supplies the generator, without identifying
an arbitrarily chosen inverse of the affine equivalence with global sections. -/
private theorem affineMap_eq_of_unit_points {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (qcM : IsQuasiCoherentModule M) (f g : M ⟶ N)
    (same : ∀ x : unitModule (Spec R) ⟶ M, x ≫ f = x ≫ g) : f = g := by
  have sections : (moduleSpecΓFunctor (R := R)).map f =
      (moduleSpecΓFunctor (R := R)).map g := by
    ext y
    let e := M.unitHomEquiv.trans (moduleSectionsTopEquiv M)
    let x : unitModule (Spec R) ⟶ M := e.symm y
    have top : x.val.app (op ⊤) (1 : Γ(Spec R, ⊤)) = y :=
      (SheafOfModules.unitHomEquiv_apply_coe M x (op ⊤)).symm.trans (e.apply_symm_apply y)
    have h := congrArg (fun b : unitModule (Spec R) ⟶ N =>
      b.val.app (op ⊤) (1 : Γ(Spec R, ⊤))) (same x)
    change f.val.app (op ⊤) (x.val.app (op ⊤) (1 : Γ(Spec R, ⊤))) =
      g.val.app (op ⊤) (x.val.app (op ⊤) (1 : Γ(Spec R, ⊤))) at h
    simpa only [top] using h
  letI : IsIso M.fromTildeΓ := isIso_fromTildeΓ_iff.mpr
    ((affineQuasiCoherent_iff_essImage R M).1 qcM)
  apply (cancel_epi M.fromTildeΓ).mp
  calc
    M.fromTildeΓ ≫ f =
        (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f) ≫ N.fromTildeΓ :=
      ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality f).symm
    _ = (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map g) ≫ N.fromTildeΓ := by rw [sections]
    _ = M.fromTildeΓ ≫ g := (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality g

/-- Actual affine chart pullbacks detect a map of scheme modules through
their original presheaf components and the canonical restriction comparison. -/
private theorem moduleMap_eq_of_affine_tests {E F : X.Modules} (f g : E ⟶ F)
    (same : ∀ U : X.affineOpens, (Scheme.Modules.pullback U.property.fromSpec).map f =
      (Scheme.Modules.pullback U.property.fromSpec).map g) : f = g := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  have basis : Opens.IsBasis (Set.range (fun U : X.affineOpens => U.1)) := by
    simpa only [Subtype.range_coe_subtype] using X.isBasis_affineOpens
  apply TopCat.Sheaf.hom_ext E.presheaf ⟨F.presheaf, F.isSheaf⟩ basis
  intro U
  suffices hU : f.val.app (op U.1) = g.val.app (op U.1) by
    ext x
    exact congrArg (fun a => a x) hU
  apply (cancel_epi (affineModuleSectionsIso U.property E).hom).mp
  rw [← affineModuleSectionsIso_naturality, ← affineModuleSectionsIso_naturality]
  congr 1
  have h : (Scheme.Modules.restrictFunctor U.property.fromSpec).map f =
      (Scheme.Modules.restrictFunctor U.property.fromSpec).map g := by
    apply (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).hom.app F)).mp
    rw [(Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).hom.naturality f,
      (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).hom.naturality g, same U]
  exact congrArg (moduleSpecΓFunctor (R := Γ(X, U.1))).map h

/-- All original test-scheme point values detect an entire module map from
a quasi-coherent source. In particular this reflects the raw comparison
square without an affine-only or global-section-only restriction. -/
theorem moduleMap_eq_of_all_test_points {E F : X.Modules}
    (qcE : IsQuasiCoherentModule E) (f g : E ⟶ F)
    (same : ∀ (Y : Scheme.{u}) (p : Y ⟶ X) (x : ModulePoint E p),
      x ≫ (Scheme.Modules.pullback p).map f = x ≫ (Scheme.Modules.pullback p).map g) : f = g := by
  apply moduleMap_eq_of_affine_tests
  intro U
  exact affineMap_eq_of_unit_points (IsQuasiCoherentModule.pullback (f := U.property.fromSpec) qcE)
    ((Scheme.Modules.pullback U.property.fromSpec).map f)
    ((Scheme.Modules.pullback U.property.fromSpec).map g)
    (fun x => same (Spec Γ(X, U.1)) U.property.fromSpec x)

end SHIGURE.PolynomialRealizations
