import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis
import Formal.SHIGURE.Part2.Schemes.DescentRechart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPseudofunctor
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialQuadraticExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelPullback

/-! # Quadratic models in the two actual integer localization frames

Implementation notes: the two members are the existing actual D(2) and
D(3) spectra. Carrier frames act contravariantly on every original typed
input and covariantly on its declared output. The state frame on D(3) is
minus the identity; parameter and value frames stay identities. Laws are
transported by actual native structure isomorphisms on every test scheme.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite

variable {X : Scheme.{u}}

/-- Encoding the original typed assignment commutes with the actual finite carrier map. -/
private theorem frame_input_symm_map {S : Type u} (E : S → X.Modules)
    (h : ∀ s, E s ⟶ E s) (Γ : List S) {Y : Scheme.{u}} (g : Y ⟶ X)
    (xs : Assignment (fun s => ModulePoint (E s) g) Γ) :
    (polynomialInputPointEquiv E Γ g).symm xs ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap h Γ) =
      (polynomialInputPointEquiv E Γ g).symm
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (h s))) := by
  apply (polynomialInputPointEquiv E Γ g).injective
  rw [polynomialInputPointEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

namespace SheafPolynomialStructure

variable {sig : Signature.{u}} (A : SheafPolynomialStructure X sig)
    (e : ∀ s, A.carrier s ≅ A.carrier s)

/-- Change actual carrier frames, using inverse input frames and forward output frames.
Implementation notes: carriers remain the same module sheaves, while the independently
specified operations are conjugated as whole natural maps on every test scheme. -/
def reframe : SheafPolynomialStructure X sig where
  carrier := A.carrier
  total f := ((SheafNaturalMap.ofModuleHom
    (polynomialInputModuleMap (fun s => (e s).inv) (sig.totalArity f).inputs)).comp
      (A.total f)).comp (SheafNaturalMap.ofModuleHom (e (sig.totalArity f).output).hom)
  quantity q := ((SheafNaturalMap.ofModuleHom
    (polynomialInputModuleMap (fun s => (e s).inv) (sig.quantityArity q).inputs)).comp
      (A.quantity q)).comp (SheafNaturalMap.ofModuleHom (e (sig.quantityArity q).output).hom)

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The reframed total primitive retains every original typed argument and its actual output frame. -/
theorem reframe_total (Y : Scheme.{u}) (g : Y ⟶ X) (f : sig.Total)
    (xs : Assignment (A.toStructure Y g).carrier (sig.totalArity f).inputs) :
    ((A.reframe e).toStructure Y g).total f xs =
      (A.toStructure Y g).total f
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv)) ≫
          (Scheme.Modules.pullback g).map (e (sig.totalArity f).output).hom := by
  change (A.total f).app Y g
      (((polynomialInputPointEquiv A.carrier _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap (fun s => (e s).inv) _)) ≫ _ = _
  rw [frame_input_symm_map]
  rfl

/-- The reframed quantity uses its original declared output sort and the same native frame formula. -/
theorem reframe_quantity (Y : Scheme.{u}) (g : Y ⟶ X) (q : sig.Quantity)
    (xs : Assignment (A.toStructure Y g).carrier (sig.quantityArity q).inputs) :
    ((A.reframe e).toStructure Y g).quantity q xs =
      (A.toStructure Y g).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv)) ≫
          (Scheme.Modules.pullback g).map (e (sig.quantityArity q).output).hom := by
  change (A.quantity q).app Y g
      (((polynomialInputPointEquiv A.carrier _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap (fun s => (e s).inv) _)) ≫ _ = _
  rw [frame_input_symm_map]
  rfl

/-- Forward then inverse frame maps cancel at each original typed position. -/
private theorem frame_assignment_cancel (Y : Scheme.{u}) (g : Y ⟶ X)
    (Γ : List sig.SortType) (xs : Assignment (A.toStructure Y g).carrier Γ) :
    (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).hom)).map
        (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv) = xs := by
  apply Assignment.ext
  intro s v
  change (xs.get v ≫ (Scheme.Modules.pullback g).map (e s).hom) ≫
      (Scheme.Modules.pullback g).map (e s).inv = xs.get v
  simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- The forward carrier frames give an actual native structure map on each test scheme. -/
def reframeTestStructureMap (Y : Scheme.{u}) (g : Y ⟶ X) :
    StructureMap (A.toStructure Y g) ((A.reframe e).toStructure Y g) where
  onSort s x := x ≫ (Scheme.Modules.pullback g).map (e s).hom
  total_comm f xs := by
    rw [reframe_total]
    have h := A.frame_assignment_cancel e Y g (sig.totalArity f).inputs xs
    exact congrArg (fun a : Assignment (A.toStructure Y g).carrier (sig.totalArity f).inputs =>
      (A.toStructure Y g).total f a ≫
        (Scheme.Modules.pullback g).map (e (sig.totalArity f).output).hom) h.symm
  quantity_comm q xs := by
    rw [reframe_quantity]
    have h := A.frame_assignment_cancel e Y g (sig.quantityArity q).inputs xs
    exact congrArg (fun a : Assignment (A.toStructure Y g).carrier (sig.quantityArity q).inputs =>
      (A.toStructure Y g).quantity q a ≫
        (Scheme.Modules.pullback g).map (e (sig.quantityArity q).output).hom) h.symm
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- A pulled-back actual carrier isomorphism acts bijectively on original module-valued points. -/
private theorem frame_point_bijective (Y : Scheme.{u}) (g : Y ⟶ X) (s) :
    Function.Bijective (fun x : ModulePoint (A.carrier s) g =>
      x ≫ (Scheme.Modules.pullback g).map (e s).hom) := by
  constructor
  · intro x y h
    have hh := congrArg (fun z => z ≫ (Scheme.Modules.pullback g).map (e s).inv) h
    simpa only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id] using hh
  · intro y
    refine ⟨y ≫ (Scheme.Modules.pullback g).map (e s).inv, ?_⟩
    simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- Every test structure is natively isomorphic to its changed actual carrier frame. -/
def reframeTestStructureIso (Y : Scheme.{u}) (g : Y ⟶ X) :
    A.toStructure Y g ≅ (A.reframe e).toStructure Y g :=
  (A.reframeTestStructureMap e Y g).iso_of_bijective_reflects
    (fun s => A.frame_point_bijective e Y g s)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- Every primitive keeps the original independent degree bound under actual carrier frames. -/
theorem HasDegreeBounds.reframe (hE : ∀ s, IsFiniteLocallyFreeModule (A.carrier s))
    (d : SheafPolynomialDegreeBounds sig) (hA : A.HasDegreeBounds d) :
    (A.reframe e).HasDegreeBounds d := by
  constructor
  · intro f
    let hI := polynomialInputModule_finiteLocallyFree A.carrier (sig.totalArity f).inputs hE
    exact (hA.1 f).linearTransport _ _ hI hI (hE _) (hE _) (d.total f)
  · intro q
    let hI := polynomialInputModule_finiteLocallyFree A.carrier (sig.quantityArity q).inputs hE
    exact (hA.2 q).linearTransport _ _ hI hI (hE _) (hE _) (d.quantity q)

end SheafPolynomialStructure

namespace SheafPolynomialModel

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
  (A : SheafPolynomialModel X T n d) (e : ∀ s, A.str.carrier s ≅ A.str.carrier s)

/-- Actual frame transport retains all ranks, degree bounds and original Laws.
The Law witness is generated by the native all-test structure isomorphism. -/
def reframe : SheafPolynomialModel X T n d where
  str := A.str.reframe e
  carrierRank s := (A.carrierRank s).ofIso (e s)
  bounded := SheafPolynomialStructure.HasDegreeBounds.reframe A.str e (fun s => (A.carrierRank s).1) d A.bounded
  holds Y g l := Structure.law_holds_of_iso (A.str.reframeTestStructureIso e Y g) (A.holds Y g l)

/-- Forward frames are actual linear model arrows with all original primitive equations. -/
def reframeHom : SheafPolynomialHom A (A.reframe e) where
  onSort s := (e s).hom
  total_comm Y g := (A.str.reframeTestStructureMap e Y g).total_comm
  quantity_comm Y g := (A.str.reframeTestStructureMap e Y g).quantity_comm

/-- Inverse frames preserve every original primitive of the reframed model. -/
def reframeInvHom : SheafPolynomialHom (A.reframe e) A where
  onSort s := (e s).inv
  total_comm Y g f xs := by
    change ((A.str.reframe e).toStructure Y g).total f xs ≫
        (Scheme.Modules.pullback g).map (e (T.signature.totalArity f).output).inv =
      (A.str.toStructure Y g).total f
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv))
    rw [A.str.reframe_total e Y g f xs]
    change ((A.str.toStructure Y g).total f _ ≫
        (Scheme.Modules.pullback g).map (e _).hom) ≫
        (Scheme.Modules.pullback g).map (e _).inv = _
    simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
  quantity_comm Y g q xs := by
    change ((A.str.reframe e).toStructure Y g).quantity q xs ≫
        (Scheme.Modules.pullback g).map (e (T.signature.quantityArity q).output).inv =
      (A.str.toStructure Y g).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv))
    rw [A.str.reframe_quantity e Y g q xs]
    change ((A.str.toStructure Y g).quantity q _ ≫
        (Scheme.Modules.pullback g).map (e _).hom) ≫
        (Scheme.Modules.pullback g).map (e _).inv = _
    simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- Actual forward/inverse frames form a whole isomorphism in the polynomial model category. -/
def reframeIso : A ≅ A.reframe e where
  hom := A.reframeHom e
  inv := A.reframeInvHom e
  hom_inv_id := by
    apply SheafPolynomialHom.ext
    funext s
    exact (e s).hom_inv_id
  inv_hom_id := by
    apply SheafPolynomialHom.ext
    funext s
    exact (e s).inv_hom_id

/-- The actual forward model isomorphism retains the given forward sheaf frame at every sort. -/
@[simp] theorem reframeIso_hom_onSort (s : T.signature.SortType) :
    (A.reframeIso e).hom.onSort s = (e s).hom := rfl

/-- The actual inverse model isomorphism retains the given inverse sheaf frame at every sort. -/
@[simp] theorem reframeIso_inv_onSort (s : T.signature.SortType) :
    (A.reframeIso e).inv.onSort s = (e s).inv := rfl

end SheafPolynomialModel

/-- Affine coordinates carry actual negated module points to negated scalar tuples. -/
private theorem affine_point_neg (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S]
    (x : ModulePoint E (sheafAffineAlgebraTest U S)) :
    sheafAffineAlgebraPointEquiv E qc U b S (-x) =
      -sheafAffineAlgebraPointEquiv E qc U b S x := by
  let g := sheafAffineAlgebraTest U S
  let V : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have inside : V.1 ≤ g ⁻¹ᵁ U.1 := by
    simp only [g, V, sheafAffineAlgebraTest, Scheme.Hom.comp_preimage,
      U.property.fromSpec_preimage_self, Scheme.Hom.preimage_top, le_refl]
  let A := Γ(Spec (.of S), ⊤)
  letI : Algebra Γ(X, U.1) A := (g.appLE U.1 V.1 inside).hom.toAlgebra
  let e := affinePullbackSectionsEquiv g E qc U V inside
  change (fun i => (Scheme.ΓSpecIso (.of S)).hom
      ((b.baseChange A).equivFun (e.symm (modulePointTopEquiv E g (-x))) i)) =
    -(fun i => (Scheme.ΓSpecIso (.of S)).hom
      ((b.baseChange A).equivFun (e.symm (modulePointTopEquiv E g x)) i))
  have hn : modulePointTopEquiv E g (-x) = -modulePointTopEquiv E g x := by
    rw [modulePointTopEquiv_apply, modulePointTopEquiv_apply]
    rfl
  rw [hn]
  simp only [map_neg, Pi.neg_apply]
  rfl

/-- Abstract functorial identity transport cancels through the actual chosen isomorphism. -/
private theorem frame_map_id {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D) (M : C) (e : G.obj M ≅ G.obj M) :
    e.inv ≫ G.map (𝟙 M) ≫ e.hom = 𝟙 (G.obj M) := by
  have h := congrArg (fun z : G.obj M ⟶ G.obj M => e.inv ≫ z ≫ e.hom) (G.map_id M)
  calc
    _ = e.inv ≫ 𝟙 (G.obj M) ≫ e.hom := h
    _ = _ := by rw [CategoryTheory.Category.id_comp]; exact e.inv_hom_id

/-- Recharting retains its entire actual transition as conjugation of the original native arrow. -/
private theorem frame_rechart_hom {C : Type*} [Category C]
    {F : CategoryTheory.Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    {I : Type*} {B : C} {U : I → C} {f : ∀ i, U i ⟶ B}
    (D : F.DescentData f) {A : ∀ i, F.obj (.mk (op (U i)))}
    (e : ∀ i, A i ≅ D.obj i) {Y : C} (q : Y ⟶ B) {i j : I}
    (p : Y ⟶ U i) (r : Y ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    (descentRechart D e).hom q p r hp hr =
      (F.map p.op.toLoc).toFunctor.map (e i).hom ≫ D.hom q p r hp hr ≫
        (F.map r.op.toLoc).toFunctor.map (e j).inv := rfl

/-- A negative identity on the output changes the whole native module arrow's sign. -/
private theorem frame_negative_sandwich {C : Type*} [Category C] [Preadditive C]
    {M N : C} (f : M ⟶ N) : 𝟙 M ≫ f ≫ (-𝟙 N) = -f := by
  rw [CategoryTheory.Category.id_comp, Preadditive.comp_neg, CategoryTheory.Category.comp_id]

/-- Postcomposition by the negative identity negates the actual module point. -/
private theorem frame_postcomp_negative {C : Type*} [Category C] [Preadditive C]
    {M N : C} (x : M ⟶ N) : x ≫ (-𝟙 N) = -x :=
  (Preadditive.comp_neg x (𝟙 N)).trans (congrArg Neg.neg (CategoryTheory.Category.comp_id x))

/-- A zero endomorphism of a nonzero actual module cannot be invertible. -/
private theorem frame_zero_not_isIso {C : Type*} [Category C] [Preadditive C]
    (M : C) (nonzero : (𝟙 M : M ⟶ M) ≠ 0) : ¬ IsIso (0 : M ⟶ M) := by
  intro h
  letI := h
  have hi := IsIso.hom_inv_id (0 : M ⟶ M)
  have hz : (0 : M ⟶ M) = 𝟙 M := by simpa only [zero_comp] using hi
  exact nonzero hz.symm

/-- A functor reads the whole recharted transition as composition of its three actual images. -/
private theorem frame_rechart_map_hom {C B : Type*} [Category C] [Category B]
    {F : CategoryTheory.Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    {I : Type*} {S : C} {U : I → C} {f : ∀ i, U i ⟶ S}
    (D : F.DescentData f) {A : ∀ i, F.obj (.mk (op (U i)))}
    (e : ∀ i, A i ≅ D.obj i) {Y : C} (K : F.obj (.mk (op Y)) ⥤ B)
    (q : Y ⟶ S) {i j : I} (p : Y ⟶ U i) (r : Y ⟶ U j)
    (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    K.map ((descentRechart D e).hom q p r hp hr) =
      K.map ((F.map p.op.toLoc).toFunctor.map (e i).hom) ≫
        K.map (D.hom q p r hp hr) ≫ K.map ((F.map r.op.toLoc).toFunctor.map (e j).inv) := by
  rw [frame_rechart_hom, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- Functoriality carries an actual inverse pair to its original inverse equation. -/
private theorem frame_functor_comp_id {C B : Type*} [Category C] [Category B]
    (K : C ⥤ B) {A A' : C} (f : A ⟶ A') (g : A' ⟶ A) (h : f ≫ g = 𝟙 A) :
    K.map f ≫ K.map g = 𝟙 (K.obj A) :=
  (K.map_comp f g).symm.trans ((congrArg K.map h).trans (K.map_id A))

/-- An abstract ordinary datum's opposite transitions map to actual inverse module maps. -/
private theorem frame_descent_inverse_map {C B : Type*} [Category C] [Category B]
    {F : CategoryTheory.Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    {I : Type*} {S : C} {U : I → C} {f : ∀ i, U i ⟶ S}
    (D : F.DescentData f) {Y : C} (K : F.obj (.mk (op Y)) ⥤ B)
    (q : Y ⟶ S) {i j : I} (p : Y ⟶ U i) (r : Y ⟶ U j)
    (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    K.map (D.hom q p r hp hr) ≫ K.map (D.hom q r p hr hp) =
      𝟙 (K.obj ((F.map p.op.toLoc).toFunctor.obj (D.obj i))) :=
  frame_functor_comp_id K _ _ ((D.hom_comp q p r p hp hr hp).trans (D.hom_self q p hp))

/-- The carrier functor reads an actual polynomial pullback arrow through its existing map comparison. -/
private theorem frame_carrier_pullback_map {X Y : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (f : Y ⟶ X) {A B : SheafPolynomialModel X T n d} (H : A ⟶ B) (s) :
    (sheafPolynomialCarrier (X := Y) (T := T) (n := n) (d := d) s).map
        (((sheafPolynomialModelsPseudofunctor T n d).map f.op.toLoc).toFunctor.map H) =
      (Scheme.Modules.pullback f).map (H.onSort s) := by
  rw [sheafPolynomialModelsPseudofunctor_map_map]
  rfl

/-- A carrier identified with the actual unit sheaf has nonzero identity whenever its section ring is nontrivial. -/
private theorem frame_unit_id_ne_zero {Y : Scheme.{u}} [Nontrivial Γ(Y, ⊤)]
    (E : Y.Modules) (e : E ≅ unitModule Y) : (𝟙 E : E ⟶ E) ≠ 0 := by
  intro h
  have hu : (𝟙 (unitModule Y) : unitModule Y ⟶ unitModule Y) = 0 := by
    calc
      _ = e.inv ≫ 𝟙 E ≫ e.hom := by
        rw [CategoryTheory.Category.id_comp]
        exact e.inv_hom_id.symm
      _ = _ := by rw [h]; simp only [comp_zero, zero_comp]
  have bad := congrArg (fun z : unitModule Y ⟶ unitModule Y => z.val.app (op ⊤) (1 : Γ(Y, ⊤))) hu
  change (1 : Γ(Y, ⊤)) = 0 at bad
  exact one_ne_zero bad

/-- An actual descent-data arrow gives the original carrier square under any fiber functor. -/
private theorem frame_descent_arrow_map_comm {C B : Type*} [Category C] [Category B]
    {F : CategoryTheory.Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    {I : Type*} {S : C} {U : I → C} {f : ∀ i, U i ⟶ S}
    {D D' : F.DescentData f} (m : D ⟶ D') {Y : C} (K : F.obj (.mk (op Y)) ⥤ B)
    (q : Y ⟶ S) {i j : I} (p : Y ⟶ U i) (r : Y ⟶ U j)
    (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    K.map ((F.map p.op.toLoc).toFunctor.map (m.hom i)) ≫ K.map (D'.hom q p r hp hr) =
      K.map (D.hom q p r hp hr) ≫ K.map ((F.map r.op.toLoc).toFunctor.map (m.hom j)) := by
  calc
    _ = K.map ((F.map p.op.toLoc).toFunctor.map (m.hom i) ≫ D'.hom q p r hp hr) :=
      (K.map_comp _ _).symm
    _ = K.map (D.hom q p r hp hr ≫ (F.map r.op.toLoc).toFunctor.map (m.hom j)) :=
      congrArg K.map (m.comm q p r hp hr)
    _ = _ := K.map_comp _ _

/-- A genuine unit carrier over a rational test cannot identify identity with its negative. -/
private theorem frame_unit_id_ne_negative {Y : Scheme.{u}} (M : Y.Modules)
    (e : M ≅ unitModule Y) (test : Γ(Y, ⊤) →+* ℚ) : (𝟙 M : M ⟶ M) ≠ -𝟙 M := by
  intro h
  have hu := congrArg (fun z : M ⟶ M => e.inv ≫ z ≫ e.hom) h
  simp only [CategoryTheory.Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp,
    Iso.inv_hom_id] at hu
  have bad := congrArg (fun z : unitModule Y ⟶ unitModule Y => test (z.val.app (op ⊤) (1 : Γ(Y, ⊤)))) hu
  change test 1 = test (-1) at bad
  norm_num only [map_one, map_neg] at bad

/-- An actual isomorphism cannot equal its negative when its source identity has that property. -/
private theorem frame_iso_hom_ne_negative {C : Type*} [Category C] [Preadditive C]
    {M N : C} (e : M ≅ N) (nonzero : (𝟙 M : M ⟶ M) ≠ -𝟙 M) : e.hom ≠ -e.hom := by
  intro h
  have hn := congrArg (fun z : M ⟶ N => z ≫ e.inv) h
  have hi : (𝟙 M : M ⟶ M) = -𝟙 M := by
    simpa only [Preadditive.neg_comp, Iso.hom_inv_id] using hn
  exact nonzero hi

/-- Changing just the second actual mark's sign contradicts a genuine nonzero isomorphism square.
The middle arrow is arbitrary: its invertibility and its provenance are not needed. -/
private theorem frame_negative_mark_square {C : Type*} [Category C] [Preadditive C]
    {E F L M : C} (a : E ≅ L) (c : L ≅ M) (d : E ⟶ F) (b : F ⟶ M)
    (nonnegative : (𝟙 E : E ⟶ E) ≠ -𝟙 E)
    (good : a.hom ≫ c.hom = d ≫ b) (bad : a.hom ≫ c.hom = d ≫ (-b)) : False := by
  have h : a.hom ≫ c.hom = -(a.hom ≫ c.hom) :=
    bad.trans ((Preadditive.comp_neg d b).trans (congrArg Neg.neg good.symm))
  exact frame_iso_hom_ne_negative (C := C) (M := E) (N := M) (a ≪≫ c) nonnegative h

/-- The actual equivalence counit recovers a whole arrow together with both endpoints. -/
private theorem frame_counit_arrow_square {C B : Type*} [Category C] [Category B]
    (e : C ≌ B) {D D' : B} (m : D ⟶ D') :
    e.functor.map (e.inverse.map m) ≫ (e.counitIso.app D').hom =
      (e.counitIso.app D).hom ≫ m := e.counitIso.hom.naturality m

/-- A negative output frame and identity input frame give the negative original transition.
Keeping the datum and theory abstract prevents unfolding any concrete descent comparison. -/
private theorem frame_polynomial_rechart_negative
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    {J : Type u} {B : Scheme.{u}} {U : J → Scheme.{u}} {f : ∀ j, U j ⟶ B}
    (D : (sheafPolynomialModelsPseudofunctor T n d).DescentData f)
    (e : ∀ j s, (D.obj j).str.carrier s ≅ (D.obj j).str.carrier s)
    (s : T.signature.SortType) {Y : Scheme.{u}} (q : Y ⟶ B) {i j : J}
    (p : Y ⟶ U i) (r : Y ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    (h0 : (e i s).inv = 𝟙 _) (h1 : (e j s).hom = -𝟙 _) :
    ((descentRechart D (fun j => ((D.obj j).reframeIso (e j)).symm)).hom q p r hp hr).onSort s = -(D.hom q p r hp hr).onSort s := by
  let P := sheafPolynomialModelsPseudofunctor T n d
  let K := sheafPolynomialCarrier (X := Y) (T := T) (n := n) (d := d) s
  let iso (j : J) := ((D.obj j).reframeIso (e j)).symm
  have hMaps := frame_rechart_map_hom (F := P) D iso K q p r hp hr
  have hpMap : K.map ((P.map p.op.toLoc).toFunctor.map (iso i).hom) =
      𝟙 ((Scheme.Modules.pullback p).obj ((D.obj i).str.carrier s)) :=
    (frame_carrier_pullback_map p (iso i).hom s).trans
      ((congrArg (Scheme.Modules.pullback p).map h0).trans ((Scheme.Modules.pullback p).map_id _))
  have mappedNeg : (Scheme.Modules.pullback r).map (-𝟙 ((D.obj j).str.carrier s)) =
      -((Scheme.Modules.pullback r).map (𝟙 ((D.obj j).str.carrier s))) :=
    (Scheme.Modules.pullback r).map_neg
  have hrMap : K.map ((P.map r.op.toLoc).toFunctor.map (iso j).inv) =
      -𝟙 ((Scheme.Modules.pullback r).obj ((D.obj j).str.carrier s)) :=
    (frame_carrier_pullback_map r (iso j).inv s).trans
      ((congrArg (Scheme.Modules.pullback r).map h1).trans
        (mappedNeg.trans (congrArg Neg.neg ((Scheme.Modules.pullback r).map_id _))))
  have hmodule := congrArg₂ (fun a b => a ≫ K.map (D.hom q p r hp hr) ≫ b) hpMap hrMap
  exact (hMaps.trans hmodule).trans (frame_negative_sandwich (C := Y.Modules) (K.map (D.hom q p r hp hr)))

/-- Any original polynomial descent arrow gives its native carrier square.
The proof is independent of any concrete global model or chosen local frames. -/
private theorem frame_polynomial_datum_arrow_square
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    {J : Type u} {B : Scheme.{u}} {U : J → Scheme.{u}} {f : ∀ j, U j ⟶ B}
    {D D' : (sheafPolynomialModelsPseudofunctor T n d).DescentData f}
    (m : D ⟶ D') (s : T.signature.SortType) {Y : Scheme.{u}} (q : Y ⟶ B) {i j : J}
    (p : Y ⟶ U i) (r : Y ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    (Scheme.Modules.pullback p).map ((m.hom i).onSort s) ≫ (D'.hom q p r hp hr).onSort s =
      (D.hom q p r hp hr).onSort s ≫ (Scheme.Modules.pullback r).map ((m.hom j).onSort s) := by
  let P := sheafPolynomialModelsPseudofunctor T n d
  let K := sheafPolynomialCarrier (X := Y) (T := T) (n := n) (d := d) s
  have h := frame_descent_arrow_map_comm (F := P) m K q p r hp hr
  have hleft : K.map ((P.map p.op.toLoc).toFunctor.map (m.hom i)) =
      (Scheme.Modules.pullback p).map ((m.hom i).onSort s) := frame_carrier_pullback_map p (m.hom i) s
  have hright : K.map ((P.map r.op.toLoc).toFunctor.map (m.hom j)) =
      (Scheme.Modules.pullback r).map ((m.hom j).onSort s) := frame_carrier_pullback_map r (m.hom j) s
  calc
    _ = K.map ((P.map p.op.toLoc).toFunctor.map (m.hom i)) ≫ K.map (D'.hom q p r hp hr) :=
      congrArg₂ (fun a b => a ≫ b) hleft.symm rfl
    _ = K.map (D.hom q p r hp hr) ≫ K.map ((P.map r.op.toLoc).toFunctor.map (m.hom j)) := h
    _ = _ := congrArg₂ (fun a b => a ≫ b) rfl hright

/-- Every original ordinary arrow gives compatible identity-interpreted primitive changes. -/
private theorem frame_identity_mixed_compatible
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (n : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) {B : Scheme.{u}} (cover : FppfCover.{u,u} B)
    {D D' : FppfPolynomialDescentData (equationTheory E) n d cover} (m : D ⟶ D') :
    PolynomialMixedCompatible E E n n d d cover D D' (Interpretation.identity (equationTheory E))
      (fun j => (m.hom j).toIdentityChange) := by
  intro s Y q i j p r hp hr
  rw [polynomialCarrierDescentData_hom, polynomialCarrierDescentData_hom]
  exact frame_polynomial_datum_arrow_square m s q p r hp hr

namespace SheafPolynomialTwoThreeDescentExamples

open SHIGURE.RealizationFamilies.Marked.Examples
open SheafPolynomialQuadraticExamples ActualModelExamples

/-- The unchanged original nonempty equation family, with its original typed terms. -/
def actualEquations : Unit → ActualPolynomialEquation signature :=
  fun _ => ⟨[.state], .state, quantityTerm, mixAtZero⟩

/-- The equation-family theory is literally the original three-sort theory. -/
theorem actualEquations_theory : equationTheory actualEquations = theory := rfl

/-- The actual integral quadratic model before changing either local frame. -/
abbrev globalModel := quadraticModel

/-- The existing localization spectra at the two original cover members. -/
def localScheme (i : Fin 2) : Scheme :=
  if i = 0 then Spec (.of (Localization.Away (2 : ℤ)))
  else Spec (.of (Localization.Away (3 : ℤ)))

/-- The cover members retain the original D(2) and D(3) localization morphisms. -/
def localMap (i : Fin 2) : localScheme i ⟶ base := by
  unfold localScheme
  split
  · exact twoThreeLocalizationMap 2
  · exact twoThreeLocalizationMap 3

/-- The actual original localization morphisms cover the original base scheme. -/
theorem localMap_cover :
    Set.range (localMap 0).base ∪ Set.range (localMap 1).base = Set.univ := by
  change Set.range (twoThreeLocalizationMap 2).base ∪
    Set.range (twoThreeLocalizationMap 3).base = Set.univ
  exact twoThreeLocalizationMap_cover

/-- Minus the actual identity is an involutive carrier isomorphism in the module-sheaf category. -/
def negativeIdentityIso {Y : Scheme} (E : Y.Modules) : E ≅ E where
  hom := -𝟙 E
  inv := -𝟙 E
  hom_inv_id := by simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    CategoryTheory.Category.id_comp]
  inv_hom_id := by simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    CategoryTheory.Category.id_comp]

/-- Pullback is performed on the actual global polynomial model before choosing local frames. -/
def localUnframed (i : Fin 2) := globalModel.pullback (localMap i)

/-- The first state frame is the identity and the second is minus the identity;
both originally shared sort frames remain identities. -/
def localFrame (i : Fin 2) (s : signature.SortType) :
    (localUnframed i).str.carrier s ≅ (localUnframed i).str.carrier s := by
  classical
  exact if i = 0 ∨ s ≠ .state then Iso.refl _ else negativeIdentityIso _

/-- The actual local model has all original Laws, with its operations transformed by the chosen frame. -/
def localModel (i : Fin 2) := (localUnframed i).reframe (localFrame i)

/-- Each local native model is recovered by its actual polynomial model isomorphism. -/
def localModelIso (i : Fin 2) : localUnframed i ≅ localModel i :=
  (localUnframed i).reframeIso (localFrame i)

/-- The original quadratic is even on every actual test scheme, including nonaffine tests. -/
theorem square_neg (Y : Scheme) (g : Y ⟶ base) (x : ModulePoint line g) :
    square.app Y g (-x) = square.app Y g x := by
  have h : (SheafNaturalMap.ofModuleHom (-𝟙 line)).comp square = square := by
    apply SheafNaturalMap.ext_affine_base_tests
    intro S _ _ z
    let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
    let v := e z
    have hx : e.symm v = z := e.symm_apply_apply z
    have hn : e.symm (-v) = -z := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact (affine_point_neg line line_finiteLocallyFree.quasiCoherent chart lineBasis S z).symm
    apply e.injective
    funext j
    cases j
    change e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S)
      (z ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest chart S)).map (-𝟙 line))) () =
        e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) z) ()
    rw [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id,
      Preadditive.comp_neg, CategoryTheory.Category.comp_id]
    calc
      _ = e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) (e.symm (-v))) () :=
        congrArg (fun a : ModulePoint line (sheafAffineAlgebraTest chart S) =>
          e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) a) ()) hn.symm
      _ = (-v ()) ^ 2 := square_affine S (-v)
      _ = v () ^ 2 := neg_sq (v ())
      _ = e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) (e.symm v)) () :=
        (square_affine S v).symm
      _ = _ := congrArg (fun a : ModulePoint line (sheafAffineAlgebraTest chart S) =>
        e (square.app (Spec (.of S)) (sheafAffineAlgebraTest chart S) a) ()) hx
  have hh := congrArg (fun η : SheafNaturalMap line line => η.app Y g x) h
  change square.app Y g (x ≫ (Scheme.Modules.pullback g).map (-𝟙 line)) = square.app Y g x at hh
  simpa only [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id,
    Preadditive.comp_neg, CategoryTheory.Category.comp_id] using hh

/-- The actual double-overlap coefficient ring is the original localization at six. -/
abbrev OverlapRing := Localization.Away (6 : ℤ)

/-- The actual overlap is Spec ℤ[1/6], independently of either model's coefficients. -/
def overlapScheme : Scheme := Spec (.of OverlapRing)

/-- The overlap remains an actual affine spectrum. -/
instance overlapScheme_isAffine : IsAffine overlapScheme :=
  inferInstanceAs (IsAffine (Spec (.of OverlapRing)))

/-- The actual overlap retains the existing localization map to the integral base. -/
def overlapMap : overlapScheme ⟶ base := twoThreeLocalizationMap 6

/-- The rational-point test is induced by the original localization universal property. -/
def overlapToRational : OverlapRing →+* ℚ :=
  IsLocalization.Away.lift (g := Int.castRingHom ℚ) (x := 6)
    (isUnit_iff_ne_zero.mpr (by norm_num))

/-- Two is nonzero on the actual overlap coefficient ring; its rational image detects it. -/
theorem overlap_two_ne_zero : (2 : OverlapRing) ≠ 0 := by
  intro h
  have hh := congrArg overlapToRational h
  norm_num only [map_ofNat, map_zero] at hh

/-- The actual overlap coefficient ring is nontrivial, as detected by its rational test. -/
instance overlapRing_nontrivial : Nontrivial OverlapRing := overlapToRational.domain_nontrivial

/-- The actual overlap section ring is nontrivial by its native spectrum section comparison. -/
instance overlapSections_nontrivial : Nontrivial Γ(overlapScheme, ⊤) :=
  (Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.surjective.nontrivial

/-- Every original sort has the identity frame on the actual D(2) member. -/
theorem localFrame_two (s : signature.SortType) : localFrame 0 s = Iso.refl _ := by
  have h : (0 : Fin 2) = 0 ∨ s ≠ .state := Or.inl rfl
  simp only [localFrame, if_pos h]

/-- The original state input and output frames on D(3) are both minus the identity. -/
theorem localFrame_three_state : localFrame 1 .state = negativeIdentityIso _ := by
  have h : ¬ ((1 : Fin 2) = 0 ∨ (SortName.state : signature.SortType) ≠ .state) := by decide
  simp only [localFrame, if_neg h]

/-- Identity input frames leave every original typed assignment unchanged. -/
private theorem localFrame_two_assignment (Y : Scheme) (g : Y ⟶ localScheme 0)
    (Γ : List signature.SortType) (xs : Assignment ((localUnframed 0).str.toStructure Y g).carrier Γ) :
    xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (localFrame 0 s).inv) = xs := by
  apply Assignment.ext
  intro s v
  change xs.get v ≫ (Scheme.Modules.pullback g).map (localFrame 0 s).inv = xs.get v
  rw [localFrame_two, Iso.refl_inv, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- The original local quantity reads the same global quadratic through the actual composition comparison. -/
theorem unframed_quantity_readout (i : Fin 2) (Y : Scheme) (g : Y ⟶ localScheme i)
    (xs : Assignment ((localUnframed i).str.toStructure Y g).carrier [.state]) :
    ((localUnframed i).str.toStructure Y g).quantity () xs ≫
        (Scheme.Modules.pullbackComp g (localMap i)).hom.app line =
      square.app Y (g ≫ localMap i)
        (xs.get .here ≫ (Scheme.Modules.pullbackComp g (localMap i)).hom.app line) := by
  have h := quadraticStructure.pullback_quantity (localMap i) Y g () xs
  rw [quadraticStructure_quantity] at h
  exact h

/-- The original typed binary primitive has the same actual quadratic readout, with parameter retained. -/
theorem unframed_mix_readout (i : Fin 2) (Y : Scheme) (g : Y ⟶ localScheme i)
    (xs : Assignment ((localUnframed i).str.toStructure Y g).carrier [.state, .parameter]) :
    ((localUnframed i).str.toStructure Y g).total .mix xs ≫
        (Scheme.Modules.pullbackComp g (localMap i)).hom.app line =
      square.app Y (g ≫ localMap i)
        (xs.get .here ≫ (Scheme.Modules.pullbackComp g (localMap i)).hom.app line) := by
  have h := quadraticStructure.pullback_total (localMap i) Y g .mix xs
  rw [quadraticStructure_mix] at h
  exact h

/-- The actual even quadratic readout cancels an inverse negative state frame at every typed input.
The readout premise is discharged below by the original native pullback primitive APIs. -/
private theorem local_state_operation_even (Y : Scheme) (g : Y ⟶ localScheme 1)
    (Γ : List signature.SortType) (v : Var Γ SortName.state)
    (op : Assignment ((localUnframed 1).str.toStructure Y g).carrier Γ →
      ModulePoint ((localUnframed 1).str.carrier .state) g)
    (readout : ∀ xs, op xs ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line =
      square.app Y (g ≫ localMap 1)
        (xs.get v ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line))
    (xs : Assignment ((localUnframed 1).str.toStructure Y g).carrier Γ) :
    op (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (localFrame 1 s).inv)) = op xs := by
  apply (cancel_mono ((Scheme.Modules.pullbackComp g (localMap 1)).hom.app line)).mp
  rw [readout, readout]
  change square.app Y (g ≫ localMap 1)
      ((xs.get v ≫ (Scheme.Modules.pullback g).map (localFrame 1 .state).inv) ≫
        (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) = _
  rw [localFrame_three_state]
  change square.app Y (g ≫ localMap 1)
      ((xs.get v ≫ (Scheme.Modules.pullback g).map (-𝟙 _)) ≫
        (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) = _
  rw [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id,
    Preadditive.comp_neg, CategoryTheory.Category.comp_id, Preadditive.neg_comp, square_neg]

/-- The first actual local quantity is x² on every original test, through its native carrier comparison. -/
theorem local_quantity_two_readout (Y : Scheme) (g : Y ⟶ localScheme 0)
    (xs : Assignment ((localModel 0).str.toStructure Y g).carrier [.state]) :
    ((localModel 0).str.toStructure Y g).quantity () xs ≫
        (Scheme.Modules.pullbackComp g (localMap 0)).hom.app line =
      square.app Y (g ≫ localMap 0)
        (xs.get .here ≫ (Scheme.Modules.pullbackComp g (localMap 0)).hom.app line) := by
  let E := (localUnframed 0).str.carrier SortName.state
  let G := Scheme.Modules.pullback g
  let op : Assignment ((localUnframed 0).str.toStructure Y g).carrier [.state] → ModulePoint E g :=
    fun a => ((localUnframed 0).str.toStructure Y g).quantity () a
  have h := (localUnframed 0).str.reframe_quantity (localFrame 0) Y g () xs
  change (((localModel 0).str.toStructure Y g).quantity () xs : ModulePoint E g) =
    op (xs.map (fun s x => x ≫ G.map (localFrame 0 s).inv)) ≫ G.map (localFrame 0 .state).hom at h
  have hi := congrArg op (localFrame_two_assignment Y g [.state] xs)
  have hf : (localFrame 0 .state).hom = 𝟙 E :=
    congrArg (fun e : E ≅ E => e.hom) (localFrame_two SortName.state)
  have ho : G.map (localFrame 0 .state).hom = 𝟙 (G.obj E) :=
    (congrArg G.map hf).trans (G.map_id E)
  have hlocal : (((localModel 0).str.toStructure Y g).quantity () xs : ModulePoint E g) = op xs :=
    h.trans ((congrArg (fun z : ModulePoint E g => z ≫ G.map (localFrame 0 .state).hom) hi).trans
      ((congrArg (fun k : G.obj E ⟶ G.obj E => op xs ≫ k) ho).trans
        (CategoryTheory.Category.comp_id (op xs))))
  exact (congrArg (fun z : ModulePoint E g =>
    z ≫ (Scheme.Modules.pullbackComp g (localMap 0)).hom.app line) hlocal).trans
      (unframed_quantity_readout 0 Y g xs)

/-- The second actual local quantity is minus x² on every original test, retaining output sign. -/
theorem local_quantity_three_readout (Y : Scheme) (g : Y ⟶ localScheme 1)
    (xs : Assignment ((localModel 1).str.toStructure Y g).carrier [.state]) :
    ((localModel 1).str.toStructure Y g).quantity () xs ≫
        (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line =
      -square.app Y (g ≫ localMap 1)
        (xs.get .here ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) := by
  let E := (localUnframed 1).str.carrier SortName.state
  let G := Scheme.Modules.pullback g
  let op : Assignment ((localUnframed 1).str.toStructure Y g).carrier [.state] → ModulePoint E g :=
    fun a => ((localUnframed 1).str.toStructure Y g).quantity () a
  have h := (localUnframed 1).str.reframe_quantity (localFrame 1) Y g () xs
  change (((localModel 1).str.toStructure Y g).quantity () xs : ModulePoint E g) =
    op (xs.map (fun s x => x ≫ G.map (localFrame 1 s).inv)) ≫ G.map (localFrame 1 .state).hom at h
  have he := local_state_operation_even Y g [.state] .here op (unframed_quantity_readout 1 Y g) xs
  have hf : (localFrame 1 .state).hom = -𝟙 E :=
    congrArg (fun e : E ≅ E => e.hom) localFrame_three_state
  have hn : G.map (-𝟙 E) = -(G.map (𝟙 E)) := G.map_neg
  have ho : G.map (localFrame 1 .state).hom = -𝟙 (G.obj E) :=
    (congrArg G.map hf).trans (hn.trans (congrArg Neg.neg (G.map_id E)))
  have hlocal : (((localModel 1).str.toStructure Y g).quantity () xs : ModulePoint E g) =
      (-op xs : ModulePoint E g) :=
    h.trans ((congrArg (fun z : ModulePoint E g => z ≫ G.map (localFrame 1 .state).hom) he).trans
      ((congrArg (fun k : G.obj E ⟶ G.obj E => op xs ≫ k) ho).trans
        (frame_postcomp_negative (op xs))))
  calc
    _ = (-op xs : ModulePoint E g) ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line :=
      congrArg (fun z : ModulePoint E g => z ≫
        (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) hlocal
    _ = -(op xs ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) :=
      Preadditive.neg_comp _ _
    _ = _ := congrArg Neg.neg (unframed_quantity_readout 1 Y g xs)

/-- The binary state primitive on D(2) has the same all-test quadratic readout as its quantity. -/
theorem local_mix_two_readout (Y : Scheme) (g : Y ⟶ localScheme 0)
    (xs : Assignment ((localModel 0).str.toStructure Y g).carrier [.state, .parameter]) :
    ((localModel 0).str.toStructure Y g).total .mix xs ≫
        (Scheme.Modules.pullbackComp g (localMap 0)).hom.app line =
      square.app Y (g ≫ localMap 0)
        (xs.get .here ≫ (Scheme.Modules.pullbackComp g (localMap 0)).hom.app line) := by
  let E := (localUnframed 0).str.carrier SortName.state
  let G := Scheme.Modules.pullback g
  let op : Assignment ((localUnframed 0).str.toStructure Y g).carrier [.state, .parameter] → ModulePoint E g :=
    fun a => ((localUnframed 0).str.toStructure Y g).total .mix a
  have h := (localUnframed 0).str.reframe_total (localFrame 0) Y g .mix xs
  change (((localModel 0).str.toStructure Y g).total .mix xs : ModulePoint E g) =
    op (xs.map (fun s x => x ≫ G.map (localFrame 0 s).inv)) ≫ G.map (localFrame 0 .state).hom at h
  have hi := congrArg op (localFrame_two_assignment Y g [.state, .parameter] xs)
  have hf : (localFrame 0 .state).hom = 𝟙 E :=
    congrArg (fun e : E ≅ E => e.hom) (localFrame_two SortName.state)
  have ho : G.map (localFrame 0 .state).hom = 𝟙 (G.obj E) :=
    (congrArg G.map hf).trans (G.map_id E)
  have hlocal : (((localModel 0).str.toStructure Y g).total .mix xs : ModulePoint E g) = op xs :=
    h.trans ((congrArg (fun z : ModulePoint E g => z ≫ G.map (localFrame 0 .state).hom) hi).trans
      ((congrArg (fun k : G.obj E ⟶ G.obj E => op xs ≫ k) ho).trans
        (CategoryTheory.Category.comp_id (op xs))))
  exact (congrArg (fun z : ModulePoint E g =>
    z ≫ (Scheme.Modules.pullbackComp g (localMap 0)).hom.app line) hlocal).trans
      (unframed_mix_readout 0 Y g xs)

/-- The original binary primitive on D(3) has output minus x², with its independent parameter still present. -/
theorem local_mix_three_readout (Y : Scheme) (g : Y ⟶ localScheme 1)
    (xs : Assignment ((localModel 1).str.toStructure Y g).carrier [.state, .parameter]) :
    ((localModel 1).str.toStructure Y g).total .mix xs ≫
        (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line =
      -square.app Y (g ≫ localMap 1)
        (xs.get .here ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) := by
  let E := (localUnframed 1).str.carrier SortName.state
  let G := Scheme.Modules.pullback g
  let op : Assignment ((localUnframed 1).str.toStructure Y g).carrier [.state, .parameter] → ModulePoint E g :=
    fun a => ((localUnframed 1).str.toStructure Y g).total .mix a
  have h := (localUnframed 1).str.reframe_total (localFrame 1) Y g .mix xs
  change (((localModel 1).str.toStructure Y g).total .mix xs : ModulePoint E g) =
    op (xs.map (fun s x => x ≫ G.map (localFrame 1 s).inv)) ≫ G.map (localFrame 1 .state).hom at h
  have he := local_state_operation_even Y g [.state, .parameter] .here op (unframed_mix_readout 1 Y g) xs
  have hf : (localFrame 1 .state).hom = -𝟙 E :=
    congrArg (fun e : E ≅ E => e.hom) localFrame_three_state
  have hn : G.map (-𝟙 E) = -(G.map (𝟙 E)) := G.map_neg
  have ho : G.map (localFrame 1 .state).hom = -𝟙 (G.obj E) :=
    (congrArg G.map hf).trans (hn.trans (congrArg Neg.neg (G.map_id E)))
  have hlocal : (((localModel 1).str.toStructure Y g).total .mix xs : ModulePoint E g) =
      (-op xs : ModulePoint E g) :=
    h.trans ((congrArg (fun z : ModulePoint E g => z ≫ G.map (localFrame 1 .state).hom) he).trans
      ((congrArg (fun k : G.obj E ⟶ G.obj E => op xs ≫ k) ho).trans
        (frame_postcomp_negative (op xs))))
  calc
    _ = (-op xs : ModulePoint E g) ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line :=
      congrArg (fun z : ModulePoint E g => z ≫
        (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) hlocal
    _ = -(op xs ≫ (Scheme.Modules.pullbackComp g (localMap 1)).hom.app line) :=
      Preadditive.neg_comp _ _
    _ = _ := congrArg Neg.neg (unframed_mix_readout 1 Y g xs)

/-- The rational algebra of the actual integral base section ring. -/
private instance rationalBaseAlgebra : Algebra Γ(base, ⊤) ℚ :=
  ((Int.castRingHom ℚ).comp (Scheme.ΓSpecIso (.of ℤ)).hom.hom).toAlgebra

/-- The canonical rational algebra test is the original rational spectrum map. -/
private theorem rational_test_eq :
    sheafAffineAlgebraTest chart ℚ = Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)) := by
  change Spec.map (CommRingCat.ofHom ((Int.castRingHom ℚ).comp (Scheme.ΓSpecIso (.of ℤ)).hom.hom)) ≫
    (isAffineOpen_top base).fromSpec = _
  rw [IsAffineOpen.fromSpec_top]
  change Spec.map (CommRingCat.ofHom ((Int.castRingHom ℚ).comp (Scheme.ΓSpecIso (.of ℤ)).hom.hom)) ≫
    (Spec (.of ℤ)).isoSpec.inv = _
  rw [Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext n
  change (Int.castRingHom ℚ) ((Scheme.ΓSpecIso (.of ℤ)).hom
    ((Scheme.ΓSpecIso (.of ℤ)).inv n)) = (Int.castRingHom ℚ) n
  exact congrArg (Int.castRingHom ℚ)
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℤ)).inv_hom_id n)

/-- The rational test factors through the actual D(6) overlap by its localization map. -/
def rationalToOverlap : Spec (.of ℚ) ⟶ overlapScheme :=
  Spec.map (CommRingCat.ofHom overlapToRational)

/-- The rational test's actual triangle to the integral base commutes. -/
theorem rationalToOverlap_triangle :
    rationalToOverlap ≫ overlapMap = sheafAffineAlgebraTest chart ℚ := by
  rw [rational_test_eq]
  unfold rationalToOverlap overlapMap twoThreeLocalizationMap
  have hInt : algebraMap ℤ OverlapRing = Int.castRingHom OverlapRing := by ext n; simp
  rw [hInt]
  exact twoThreeSpec_base overlapToRational

/-- The original positive-coefficient quadratic model restricted to the actual overlap. -/
def overlapUnframed := globalModel.pullback overlapMap

/-- A wrong positive coefficient on the second chart proposes a negative state map
between the two canonically identified positive-coefficient overlap models. -/
def badCoefficientMaps : SheafPolynomialCarrierMaps
    (Interpretation.identity theory) overlapUnframed overlapUnframed
  | .state => -𝟙 _
  | .parameter => 𝟙 _
  | .value => 𝟙 _

/-- The actual rational test rules out a native quadratic-model endomorphism
whose original state function is negation. -/
private theorem negative_native_test_false (g : Spec (.of ℚ) ⟶ base)
    (hg : g = sheafAffineAlgebraTest chart ℚ)
    (f : globalModel.toModel (Spec (.of ℚ)) g ⟶ globalModel.toModel (Spec (.of ℚ)) g)
    (hf : ∀ x : ModulePoint line g, f.hom.onSort .state x = (-x : ModulePoint line g)) : False := by
  subst g
  let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis ℚ
  let x : ModulePoint line (sheafAffineAlgebraTest chart ℚ) := e.symm (fun _ : Unit => (1 : ℚ))
  let xs : Assignment
      (fun s : signature.SortType => ModulePoint (globalModel.str.carrier s)
        (sheafAffineAlgebraTest chart ℚ)) [SortName.state] :=
    Assignment.cons x Assignment.empty
  have h := f.hom.quantity_comm () xs
  change f.hom.onSort .state ((quadraticStructure.toStructure _ _).quantity () xs) =
    (quadraticStructure.toStructure _ _).quantity () (xs.map f.hom.onSort) at h
  rw [quadraticStructure_quantity, quadraticStructure_quantity] at h
  change f.hom.onSort .state (square.app _ _ x) = square.app _ _ (f.hom.onSort .state x) at h
  rw [hf, hf, square_neg] at h
  have hx : e (square.app _ _ x) () = (1 : ℚ) := by
    simpa only [one_pow] using square_affine ℚ (fun _ : Unit => (1 : ℚ))
  have hn := congrFun (affine_point_neg line line_finiteLocallyFree.quasiCoherent
    chart lineBasis ℚ (square.app _ _ x)) ()
  change e (-square.app _ _ x) () = -e (square.app _ _ x) () at hn
  rw [hx] at hn
  have hscalar := congrArg (fun a : ModulePoint line (sheafAffineAlgebraTest chart ℚ) => e a ()) h
  have bad : -(1 : ℚ) = 1 := hn.symm.trans (hscalar.trans hx)
  norm_num at bad

/-- The native quantity square fails on the actual overlap with the wrong coefficient sign.
Its rational test lies over D(6); the discrepancy is the same nonzero two in that overlap ring. -/
theorem badCoefficient_not_preserves :
    ¬ SheafPolynomialPreserves (Interpretation.identity theory)
      overlapUnframed overlapUnframed badCoefficientMaps := by
  intro preserves
  let H := SheafPolynomialHom.ofIdentityChange
    (⟨badCoefficientMaps, preserves⟩ : SheafPolynomialChange
      (Interpretation.identity theory) overlapUnframed overlapUnframed)
  let e := globalModel.pullbackTestModelIso overlapMap (Spec (.of ℚ)) rationalToOverlap
  let f := e.inv ≫ H.toNativeModelHom (Spec (.of ℚ)) rationalToOverlap ≫ e.hom
  apply negative_native_test_false (rationalToOverlap ≫ overlapMap) rationalToOverlap_triangle f
  intro x
  let y : ModulePoint ((Scheme.Modules.pullback overlapMap).obj line) rationalToOverlap :=
    e.inv.hom.onSort .state x
  have hy : e.hom.hom.onSort .state y = x := by
    have hh := congrArg (fun k : globalModel.toModel (Spec (.of ℚ)) (rationalToOverlap ≫ overlapMap) ⟶
        globalModel.toModel (Spec (.of ℚ)) (rationalToOverlap ≫ overlapMap) => k.hom.onSort .state x)
      e.inv_hom_id
    simpa only [Model.comp_apply, Model.id_apply] using hh
  change e.hom.hom.onSort .state
    ((H.toNativeModelHom (Spec (.of ℚ)) rationalToOverlap).hom.onSort .state y) = -x
  rw [SheafPolynomialHom.toNativeModelHom_apply]
  change e.hom.hom.onSort .state
    (y ≫ (Scheme.Modules.pullback rationalToOverlap).map (-𝟙 _)) = -x
  rw [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id,
    Preadditive.comp_neg, CategoryTheory.Category.comp_id]
  change (-y) ≫ (Scheme.Modules.pullbackComp rationalToOverlap overlapMap).hom.app line = -x
  rw [Preadditive.neg_comp]
  exact congrArg (fun z : ModulePoint line (rationalToOverlap ≫ overlapMap) => -z) hy

/-- The original two actual localization morphisms are jointly surjective. -/
private theorem localMap_jointly_surjective (x : base) : ∃ i y, localMap i y = x := by
  have hx : x ∈ Set.range (localMap 0).base ∪ Set.range (localMap 1).base := by
    rw [localMap_cover]
    trivial
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨0, y, hy⟩
  · exact ⟨1, y, hy⟩

/-- The actual D(2), D(3) family is an fppf cover, with its original scheme maps. -/
def localCover : FppfCover base :=
  Scheme.Cover.mkOfCovers (P := FppfComponent) (Fin 2) localScheme localMap
    localMap_jointly_surjective (by
      intro i
      fin_cases i
      · change Flat (twoThreeLocalizationMap 2) ∧ LocallyOfFinitePresentation (twoThreeLocalizationMap 2)
        unfold twoThreeLocalizationMap
        exact ⟨inferInstance, inferInstance⟩
      · change Flat (twoThreeLocalizationMap 3) ∧ LocallyOfFinitePresentation (twoThreeLocalizationMap 3)
        unfold twoThreeLocalizationMap
        exact ⟨inferInstance, inferInstance⟩)

/-- The ordinary canonical descent datum of the actual global quadratic model. -/
def canonicalData : (sheafPolynomialModelsPseudofunctor theory (fun _ => 1) quadraticBounds).DescentData localMap :=
  ((sheafPolynomialModelsPseudofunctor theory (fun _ => 1) quadraticBounds).toDescentData localMap).obj globalModel

/-- The original local models and all their actual transitions form an ordinary descent datum.
Implementation notes: existing descentRechart generates naturality, self and triple
identities from the actual local model isomorphisms, without an effectivity premise. -/
def localData : (sheafPolynomialModelsPseudofunctor theory (fun _ => 1) quadraticBounds).DescentData localMap :=
  descentRechart canonicalData (fun i => (localModelIso i).symm)

/-- The whole changed-frame datum recovers the original canonical datum through actual local isomorphisms. -/
def localDataIso : localData ≅ canonicalData :=
  descentRechartIso canonicalData (fun i => (localModelIso i).symm)

/-- The ordinary datum retains each actual local Law-carrying model. -/
@[simp] theorem localData_obj (i : Fin 2) : localData.obj i = localModel i := rfl

/-- The actual transition between two local models on any original overlap test. -/
def transition {Y : Scheme} (q : Y ⟶ base) {i j : Fin 2}
    (p : Y ⟶ localScheme i) (r : Y ⟶ localScheme j)
    (hp : p ≫ localMap i = q) (hr : r ≫ localMap j = q) :=
  @CategoryTheory.Pseudofunctor.DescentData.iso Scheme inferInstance
    (sheafPolynomialModelsPseudofunctor theory (fun _ => 1) quadraticBounds) (Fin 2) base localScheme localMap localData Y q i j p r hp hr

/-- The named pseudofunctor object comparison recovers the actual pulled local model. -/
private theorem local_pullback_obj_eq {Y : Scheme} (i : Fin 2) (p : Y ⟶ localScheme i) :
    ((sheafPolynomialModelsPseudofunctor theory (fun _ => 1) quadraticBounds).map p.op.toLoc).toFunctor.obj (localData.obj i) = (localModel i).pullback p :=
  (sheafPolynomialModelsPseudofunctor_map_obj theory (fun _ => 1) quadraticBounds p
    (localData.obj i)).trans
      (congrArg (fun A : SheafPolynomialModel (localScheme i) theory (fun _ => 1) quadraticBounds =>
        A.pullback p) (localData_obj i))

/-- The original ordinary transition transported through named endpoint equalities.
Its endpoints are the actual native pullbacks, without a forced definitional comparison. -/
def transitionNative {Y : Scheme} (q : Y ⟶ base) {i j : Fin 2}
    (p : Y ⟶ localScheme i) (r : Y ⟶ localScheme j)
    (hp : p ≫ localMap i = q) (hr : r ≫ localMap j = q) :
    (localModel i).pullback p ≅ (localModel j).pullback r :=
  (eqToIso (local_pullback_obj_eq i p)).symm ≪≫ transition q p r hp hr ≪≫
    eqToIso (local_pullback_obj_eq j r)

/-- The global state collapse is an actual polynomial-model arrow, before restriction to either chart. -/
def globalCollapse : globalModel ⟶ globalModel :=
  SheafPolynomialHom.ofIdentityChange SheafPolynomialQuadraticExamples.collapseChange

/-- All local collapse arrows commute with the complete ordinary transition datum. -/
def localCollapse : localData ⟶ localData :=
  localDataIso.hom ≫
    ((sheafPolynomialModelsPseudofunctor theory (fun _ => 1) quadraticBounds).toDescentData localMap).map globalCollapse ≫
      localDataIso.inv

/-- Reading the local state arrow retains the actual conjugated original sheaf map. -/
theorem localCollapse_onSort (i : Fin 2) (s : signature.SortType) :
    (localCollapse.hom i).onSort s =
      (localFrame i s).inv ≫ (Scheme.Modules.pullback (localMap i)).map
        (SheafPolynomialQuadraticExamples.collapseMaps s) ≫ (localFrame i s).hom := rfl

/-- The original state component is zero in each independently framed actual local model. -/
@[simp] theorem localCollapse_state (i : Fin 2) : (localCollapse.hom i).onSort .state = 0 := by
  rw [localCollapse_onSort]
  change (localFrame i .state).inv ≫
    (Scheme.Modules.pullback (localMap i)).map (0 : line ⟶ line) ≫ (localFrame i .state).hom = 0
  simp only [CategoryTheory.Functor.map_zero, comp_zero, zero_comp]

/-- The actual shared parameter sheaf remains fixed on both local charts. -/
@[simp] theorem localCollapse_parameter (i : Fin 2) :
    (localCollapse.hom i).onSort .parameter = 𝟙 _ := by
  rw [localCollapse_onSort]
  change (localFrame i .parameter).inv ≫
    (Scheme.Modules.pullback (localMap i)).map (𝟙 line) ≫ (localFrame i .parameter).hom = 𝟙 _
  exact frame_map_id (Scheme.Modules.pullback (localMap i)) line (localFrame i .parameter)

/-- The actual shared observation-value sheaf remains fixed on both local charts. -/
@[simp] theorem localCollapse_value (i : Fin 2) :
    (localCollapse.hom i).onSort .value = 𝟙 _ := by
  rw [localCollapse_onSort]
  change (localFrame i .value).inv ≫
    (Scheme.Modules.pullback (localMap i)).map (𝟙 line) ≫ (localFrame i .value).hom = 𝟙 _
  exact frame_map_id (Scheme.Modules.pullback (localMap i)) line (localFrame i .value)

/-- Each local ordinary arrow gives the whole original translated primitive change. -/
def localPrimitiveChange (i : Fin 2) := (localCollapse.hom i).toIdentityChange

/-- Each local collapse evaluates to an actual native model arrow on every original test. -/
def localNativeCollapse (i : Fin 2) (Y : Scheme) (g : Y ⟶ localScheme i) :=
  (localCollapse.hom i).toNativeModelHom Y g

/-- The native local arrow has state zero on every original test scheme. -/
theorem localNativeCollapse_state (i : Fin 2) (Y : Scheme) (g : Y ⟶ localScheme i)
    (x : ModulePoint ((localModel i).str.carrier .state) g) :
    (localNativeCollapse i Y g).hom.onSort .state x =
      (0 : ModulePoint ((localModel i).str.carrier .state) g) := by
  change ((localCollapse.hom i).toNativeModelHom Y g).hom.onSort .state x =
    (0 : ModulePoint ((localModel i).str.carrier .state) g)
  rw [SheafPolynomialHom.toNativeModelHom_apply, localCollapse_state,
    CategoryTheory.Functor.map_zero, comp_zero]

/-- The state transition on a cross overlap is minus the original canonical module comparison. -/
theorem cross_transition_state {Y : Scheme} (q : Y ⟶ base)
    (p : Y ⟶ localScheme 0) (r : Y ⟶ localScheme 1)
    (hp : p ≫ localMap 0 = q) (hr : r ≫ localMap 1 = q) :
    (localData.hom q p r hp hr).onSort .state =
      -((canonicalData.hom q p r hp hr).onSort .state) := by
  have h0 : (0 : Fin 2) = 0 ∨ (SortName.state : signature.SortType) ≠ .state := Or.inl rfl
  have h1 : ¬ ((1 : Fin 2) = 0 ∨ (SortName.state : signature.SortType) ≠ .state) := by decide
  have e0 : (localFrame 0 .state).inv = 𝟙 _ := by
    simp only [localFrame, if_pos h0, Iso.refl_inv]
  have e1 : (localFrame 1 .state).hom = -𝟙 _ := by
    simp only [localFrame, if_neg h1, negativeIdentityIso]
  exact frame_polynomial_rechart_negative canonicalData localFrame
    SortName.state q p r hp hr e0 e1

/-- Relative to the original canonical carrier comparison the actual cross transition is minus one. -/
theorem cross_transition_normalized {Y : Scheme} (q : Y ⟶ base)
    (p : Y ⟶ localScheme 0) (r : Y ⟶ localScheme 1)
    (hp : p ≫ localMap 0 = q) (hr : r ≫ localMap 1 = q) :
    (localData.hom q p r hp hr).onSort .state ≫
        (canonicalData.hom q r p hr hp).onSort .state = -𝟙 _ := by
  rw [cross_transition_state, Preadditive.neg_comp]
  let K := sheafPolynomialCarrier (X := Y) (T := theory) (n := fun _ => 1)
    (d := quadraticBounds) SortName.state
  exact congrArg Neg.neg (frame_descent_inverse_map canonicalData K q p r hp hr)

/-- The existing restriction from the actual D(6) overlap to D(2). -/
def overlapToTwo : overlapScheme ⟶ localScheme 0 :=
  Spec.map (CommRingCat.ofHom twoThreeOverlapTwoRingHom)

/-- The existing restriction from the actual D(6) overlap to D(3). -/
def overlapToThree : overlapScheme ⟶ localScheme 1 :=
  Spec.map (CommRingCat.ofHom twoThreeOverlapThreeRingHom)

/-- The original D(6) to D(2) restriction retains its actual base triangle. -/
theorem overlapToTwo_triangle : overlapToTwo ≫ localMap 0 = overlapMap := by
  change Spec.map (CommRingCat.ofHom twoThreeOverlapTwoRingHom) ≫
    twoThreeLocalizationMap 2 = twoThreeLocalizationMap 6
  unfold twoThreeLocalizationMap
  have h2 : algebraMap ℤ (Localization.Away (2 : ℤ)) = Int.castRingHom _ := by ext n; simp
  have h6 : algebraMap ℤ OverlapRing = Int.castRingHom _ := by ext n; simp
  rw [h2, h6]
  exact twoThreeSpec_base twoThreeOverlapTwoRingHom

/-- The original D(6) to D(3) restriction retains its actual base triangle. -/
theorem overlapToThree_triangle : overlapToThree ≫ localMap 1 = overlapMap := by
  change Spec.map (CommRingCat.ofHom twoThreeOverlapThreeRingHom) ≫
    twoThreeLocalizationMap 3 = twoThreeLocalizationMap 6
  unfold twoThreeLocalizationMap
  have h3 : algebraMap ℤ (Localization.Away (3 : ℤ)) = Int.castRingHom _ := by ext n; simp
  have h6 : algebraMap ℤ OverlapRing = Int.castRingHom _ := by ext n; simp
  rw [h3, h6]
  exact twoThreeSpec_base twoThreeOverlapThreeRingHom

/-- The actual overlap transition is the original whole native model isomorphism, with named endpoint transport. -/
def overlapTransition :=
  transitionNative overlapMap overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle

/-- The original overlap source carrier is the actual structure line via its two native pullback-unit comparisons. -/
def overlapSourceUnitIso :
    ((localModel 0).pullback overlapToTwo).str.carrier .state ≅ unitModule overlapScheme :=
  (Scheme.Modules.pullback overlapToTwo).mapIso
      (RealizationFamilies.unitModulePullbackIso (localMap 0)) ≪≫
    RealizationFamilies.unitModulePullbackIso overlapToTwo

/-- The actual local collapse as a native polynomial-model arrow, independently of the descent-data presentation. -/
def nativeLocalCollapse (i : Fin 2) : localModel i ⟶ localModel i :=
  (localModelIso i).inv ≫ globalCollapse.pullback (localMap i) ≫ (localModelIso i).hom

/-- Its original state component is zero as an actual sheaf map. -/
theorem nativeLocalCollapse_state (i : Fin 2) : (nativeLocalCollapse i).onSort .state = 0 := by
  change (localFrame i .state).inv ≫
      (Scheme.Modules.pullback (localMap i)).map (0 : line ⟶ line) ≫ (localFrame i .state).hom = 0
  simp only [CategoryTheory.Functor.map_zero, comp_zero, zero_comp]

/-- The zero state map stays noninvertible on the genuine nonzero overlap carrier. -/
theorem nativeLocalCollapse_state_not_isIso :
    ¬ IsIso ((Scheme.Modules.pullback overlapToTwo).map ((nativeLocalCollapse 0).onSort .state)) := by
  let E := ((localModel 0).pullback overlapToTwo).str.carrier SortName.state
  have hz : (Scheme.Modules.pullback overlapToTwo).map ((nativeLocalCollapse 0).onSort .state) =
      (0 : E ⟶ E) :=
    (congrArg (Scheme.Modules.pullback overlapToTwo).map (nativeLocalCollapse_state 0)).trans
      ((Scheme.Modules.pullback overlapToTwo).map_zero _ _)
  intro h
  have hzero : IsIso (0 : E ⟶ E) := Eq.mp (congrArg (fun f : E ⟶ E => IsIso f) hz) h
  exact frame_zero_not_isIso E (frame_unit_id_ne_zero E overlapSourceUnitIso) hzero

/-- Two actual native local model arrows with incompatible state maps: zero on D(2), identity on D(3). -/
def badLocalCollapse (i : Fin 2) : localModel i ⟶ localModel i := by
  classical
  exact if i = 0 then nativeLocalCollapse i else 𝟙 _

/-- The first bad family component is the actual zero state map. -/
theorem badLocalCollapse_two_state : (badLocalCollapse 0).onSort .state = 0 := by
  rw [badLocalCollapse, if_pos rfl]
  exact nativeLocalCollapse_state 0

/-- The second bad family component is the actual identity state map. -/
theorem badLocalCollapse_three_state : (badLocalCollapse 1).onSort .state = 𝟙 _ := by
  rw [badLocalCollapse, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  rfl

/-- The bad local native arrows fail the original state-transition square on the actual D(6) overlap.
The inverse of the whole native transition turns the proposed equation into zero equals identity. -/
theorem badLocalCollapse_not_compatible :
    ¬ ((Scheme.Modules.pullback overlapToTwo).map ((badLocalCollapse 0).onSort .state) ≫
        overlapTransition.hom.onSort .state =
      overlapTransition.hom.onSort .state ≫
        (Scheme.Modules.pullback overlapToThree).map ((badLocalCollapse 1).onSort .state)) := by
  intro h
  rw [badLocalCollapse_two_state, badLocalCollapse_three_state,
    CategoryTheory.Functor.map_zero, zero_comp] at h
  let E := ((localModel 0).pullback overlapToTwo).str.carrier SortName.state
  let F := ((localModel 1).pullback overlapToThree).str.carrier SortName.state
  have hid : (Scheme.Modules.pullback overlapToThree).map
      (𝟙 ((localModel 1).str.carrier SortName.state)) = 𝟙 F :=
    (Scheme.Modules.pullback overlapToThree).map_id _
  have hpost : overlapTransition.hom.onSort .state ≫
      (Scheme.Modules.pullback overlapToThree).map (𝟙 ((localModel 1).str.carrier SortName.state)) =
      overlapTransition.hom.onSort .state :=
    (congrArg (fun z : F ⟶ F => overlapTransition.hom.onSort .state ≫ z) hid).trans
      (CategoryTheory.Category.comp_id _)
  have hzero : (0 : E ⟶ F) = overlapTransition.hom.onSort .state := h.trans hpost
  have hn := congrArg (fun z : E ⟶ F => z ≫ overlapTransition.inv.onSort SortName.state) hzero
  let K := sheafPolynomialCarrier (X := overlapScheme) (T := theory) (n := fun _ => 1)
    (d := quadraticBounds) SortName.state
  have hi := frame_functor_comp_id K overlapTransition.hom overlapTransition.inv overlapTransition.hom_inv_id
  have hz : (0 : E ⟶ E) = 𝟙 E :=
    (show (0 : E ⟶ E) = overlapTransition.hom.onSort .state ≫
      overlapTransition.inv.onSort .state from by simpa only [zero_comp] using hn).trans hi
  exact frame_unit_id_ne_zero E overlapSourceUnitIso hz.symm

/-- The actual collapse supplies a positive instance of ordinary mixed-change compatibility. -/
theorem localMixedCompatible : PolynomialMixedCompatible actualEquations actualEquations
    (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds localCover localData localData
    (Interpretation.identity theory) localPrimitiveChange :=
  frame_identity_mixed_compatible actualEquations (fun _ => 1) quadraticBounds localCover localCollapse

/-- The wrong family still consists of individually lawful native primitive changes. -/
def badLocalPrimitiveChange (i : Fin 2) := (badLocalCollapse i).toIdentityChange

/-- The same actual bad-H family fails the original mixed-change compatibility predicate. -/
theorem badMixed_not_compatible : ¬ PolynomialMixedCompatible actualEquations actualEquations
    (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds localCover localData localData
    (Interpretation.identity theory) badLocalPrimitiveChange := by
  intro compatible
  have h := compatible SortName.state (Y := overlapScheme) overlapMap
    (r := (0 : Fin 2)) (l := (1 : Fin 2)) overlapToTwo overlapToThree
    overlapToTwo_triangle overlapToThree_triangle
  rw [polynomialCarrierDescentData_hom, polynomialCarrierDescentData_hom] at h
  change (Scheme.Modules.pullback overlapToTwo).map ((badLocalCollapse 0).onSort .state) ≫
      (localData.hom overlapMap overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle).onSort .state =
    (localData.hom overlapMap overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle).onSort .state ≫
      (Scheme.Modules.pullback overlapToThree).map ((badLocalCollapse 1).onSort .state) at h
  rw [badLocalCollapse_two_state, badLocalCollapse_three_state, CategoryTheory.Functor.map_zero, zero_comp] at h
  let P := sheafPolynomialModelsPseudofunctor theory (fun _ => 1) quadraticBounds
  let K := sheafPolynomialCarrier (X := overlapScheme) (T := theory) (n := fun _ => 1)
    (d := quadraticBounds) SortName.state
  let E := K.obj ((P.map overlapToTwo.op.toLoc).toFunctor.obj (localData.obj 0))
  let F := K.obj ((P.map overlapToThree.op.toLoc).toFunctor.obj (localData.obj 1))
  let t := (localData.hom overlapMap overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle).onSort .state
  let u := (localData.hom overlapMap overlapToThree overlapToTwo overlapToThree_triangle overlapToTwo_triangle).onSort .state
  have hid : (Scheme.Modules.pullback overlapToThree).map
      (𝟙 ((localModel 1).str.carrier SortName.state)) = 𝟙 F :=
    (Scheme.Modules.pullback overlapToThree).map_id _
  have hpost := (congrArg (fun z : F ⟶ F => t ≫ z) hid).trans (CategoryTheory.Category.comp_id t)
  have hz : (0 : E ⟶ F) = t := h.trans hpost
  have hc := frame_descent_inverse_map localData K overlapMap overlapToTwo overlapToThree
    overlapToTwo_triangle overlapToThree_triangle
  have hn := congrArg (fun z : E ⟶ F => z ≫ u) hz
  have he : E = ((localModel 0).pullback overlapToTwo).str.carrier SortName.state :=
    congrArg (fun M : SheafPolynomialModel overlapScheme theory (fun _ => 1) quadraticBounds =>
      M.str.carrier SortName.state) (local_pullback_obj_eq 0 overlapToTwo)
  let eunit : E ≅ unitModule overlapScheme := eqToIso he ≪≫ overlapSourceUnitIso
  have impossible : (0 : E ⟶ E) = 𝟙 E :=
    (show (0 : E ⟶ E) = t ≫ u from by simpa only [zero_comp] using hn).trans hc
  exact frame_unit_id_ne_zero E eunit impossible.symm

/-- The actual parameter marks are the given inverse carrier frames to the fixed original line. -/
def parameterMark (i : Fin 2) :
    (localData.obj i).str.carrier .parameter ≅ (Scheme.Modules.pullback (localMap i)).obj line :=
  (sheafPolynomialCarrier (X := localScheme i) (T := theory) (n := fun _ => 1)
    (d := quadraticBounds) SortName.parameter).mapIso (localModelIso i).symm

/-- Each specified parameter mark retains the original whole local-datum comparison component. -/
theorem parameterMark_hom (i : Fin 2) :
    (parameterMark i).hom = (localDataIso.hom.hom i).onSort .parameter := rfl

/-- The original parameter is a fixed sheaf on both actual charts, with its ordinary mark squares proved. -/
theorem parameterMark_compatible : PolynomialFixedMarkCompatible actualEquations (fun _ => 1)
    quadraticBounds localCover localData SortName.parameter line line_finiteLocallyFree.quasiCoherent parameterMark := by
  intro Y q i j p r hp hr
  rw [polynomialCarrierDescentData_hom]
  have h := frame_polynomial_datum_arrow_square localDataIso.hom SortName.parameter q p r hp hr
  have hc : (canonicalData.hom q p r hp hr).onSort SortName.parameter =
      RealizationFamilies.canonicalModuleTransition localCover line line_finiteLocallyFree.quasiCoherent q p r hp hr :=
    polynomialComparison_hom_onSort theory (fun _ => 1) quadraticBounds localCover globalModel q p r hp hr SortName.parameter
  calc
    _ = (Scheme.Modules.pullback p).map ((localDataIso.hom.hom i).onSort .parameter) ≫
        (canonicalData.hom q p r hp hr).onSort .parameter :=
      congrArg₂ (fun a b => a ≫ b) (congrArg (Scheme.Modules.pullback p).map (parameterMark_hom i)) hc.symm
    _ = _ := h
    _ = _ := congrArg (fun z => (localData.hom q p r hp hr).onSort .parameter ≫ z)
      (congrArg (Scheme.Modules.pullback r).map (parameterMark_hom j).symm)

/-- A different genuine isomorphism mark is used on D(3), keeping the original actual local models. -/
def badParameterMark (i : Fin 2) :
    (localData.obj i).str.carrier .parameter ≅ (Scheme.Modules.pullback (localMap i)).obj line := by
  classical
  exact if i = 0 then parameterMark i else negativeIdentityIso _ ≪≫ parameterMark i

/-- The first wrong-family mark agrees with the original actual parameter mark. -/
private theorem badParameterMark_two_hom : (badParameterMark 0).hom = (parameterMark 0).hom := by
  rw [badParameterMark, if_pos rfl]

/-- The second wrong-family mark is minus the original genuine isomorphism mark. -/
private theorem badParameterMark_three_hom : (badParameterMark 1).hom = -(parameterMark 1).hom := by
  rw [badParameterMark, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  change (-𝟙 _) ≫ (parameterMark 1).hom = -(parameterMark 1).hom
  exact (Preadditive.neg_comp (𝟙 _) (parameterMark 1).hom).trans
    (congrArg Neg.neg (CategoryTheory.Category.id_comp _))

/-- Actual isomorphism marks can fail the original fixed-mark predicate on D(6).
This negative instance is independent of the bad-H family. -/
theorem badParameterMark_not_compatible : ¬ PolynomialFixedMarkCompatible actualEquations (fun _ => 1)
    quadraticBounds localCover localData SortName.parameter line line_finiteLocallyFree.quasiCoherent badParameterMark := by
  intro compatible
  have good := parameterMark_compatible (Y := overlapScheme) overlapMap
    (r := (0 : Fin 2)) (l := (1 : Fin 2)) overlapToTwo overlapToThree
    overlapToTwo_triangle overlapToThree_triangle
  have bad := compatible (Y := overlapScheme) overlapMap (r := (0 : Fin 2)) (l := (1 : Fin 2))
    overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle
  rw [polynomialCarrierDescentData_hom (equationTheory actualEquations) (fun _ => 1)
    quadraticBounds localCover localData overlapMap (i := (0 : Fin 2)) (j := (1 : Fin 2))
    overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle SortName.parameter] at good bad
  let P := Scheme.Modules.pullback overlapToTwo
  let R := Scheme.Modules.pullback overlapToThree
  let E : overlapScheme.Modules := P.obj ((localData.obj (0 : Fin 2)).str.carrier SortName.parameter)
  let F : overlapScheme.Modules := R.obj ((localData.obj (1 : Fin 2)).str.carrier SortName.parameter)
  let L : overlapScheme.Modules := P.obj ((Scheme.Modules.pullback (localMap 0)).obj line)
  let M : overlapScheme.Modules := R.obj ((Scheme.Modules.pullback (localMap 1)).obj line)
  let c : L ⟶ M := RealizationFamilies.canonicalModuleTransition localCover line line_finiteLocallyFree.quasiCoherent
    overlapMap (i := (0 : Fin 2)) (j := (1 : Fin 2))
      overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle
  let cIso : L ≅ M :=
    RealizationFamilies.moduleCompositionIso (localMap 0) overlapToTwo overlapMap overlapToTwo_triangle line ≪≫
      (RealizationFamilies.moduleCompositionIso (localMap 1) overlapToThree overlapMap overlapToThree_triangle line).symm
  have hc : c = cIso.hom :=
    RealizationFamilies.canonicalModuleTransition_eq_composition localCover line line_finiteLocallyFree.quasiCoherent
      overlapMap (i := (0 : Fin 2)) (j := (1 : Fin 2))
        overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle
  let a : E ≅ L := P.mapIso (parameterMark 0)
  let d : E ⟶ F :=
    (localData.hom overlapMap (i₁ := (0 : Fin 2)) (i₂ := (1 : Fin 2))
      overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle).onSort SortName.parameter
  let b : F ⟶ M := R.map (parameterMark 1).hom
  have hl := congrArg P.map badParameterMark_two_hom
  have hr : R.map (badParameterMark 1).hom = -(R.map (parameterMark 1).hom) :=
    (congrArg R.map badParameterMark_three_hom).trans R.map_neg
  have hleft : P.map (badParameterMark 0).hom ≫ c = P.map (parameterMark 0).hom ≫ c :=
    congrArg (fun z => z ≫ c) hl
  have good' : a.hom ≫ cIso.hom = d ≫ b :=
    (congrArg (fun z : L ⟶ M => a.hom ≫ z) hc).symm.trans good
  have bad' : a.hom ≫ cIso.hom = d ≫ (-b) :=
    (congrArg (fun z : L ⟶ M => a.hom ≫ z) hc).symm.trans
      (hleft.symm.trans (bad.trans (congrArg (fun z : F ⟶ M => d ≫ z) hr)))
  let eunit : E ≅ unitModule overlapScheme := a ≪≫
    P.mapIso (RealizationFamilies.unitModulePullbackIso (localMap 0)) ≪≫
      RealizationFamilies.unitModulePullbackIso overlapToTwo
  let test : Γ(overlapScheme, ⊤) →+* ℚ := overlapToRational.comp (Scheme.ΓSpecIso (.of OverlapRing)).hom.hom
  have nonnegative : (𝟙 E : E ⟶ E) ≠ -𝟙 E := frame_unit_id_ne_negative E eunit test
  exact frame_negative_mark_square (C := overlapScheme.Modules) (E := E) (F := F) (L := L) (M := M)
    a cIso d b nonnegative good' bad'

/-- The proved whole comparison equivalence is applied to the unchanged literal equation theory and actual cover. -/
def recoveryEquivalence := fppfPolynomialComparisonEquivalence actualEquations (fun _ => 1) quadraticBounds localCover

/-- The actual inverse recovers a global polynomial model from the original whole nonidentity local datum. -/
def recoveredModel := recoveryEquivalence.inverse.obj localData

/-- The actual inverse recovers the whole noninvertible model change from its original local native arrows. -/
def recoveredCollapse := recoveryEquivalence.inverse.map localCollapse

/-- The actual equivalence counit recovers the original whole datum, including every original transition. -/
def wholeRecovery := recoveryEquivalence.counitIso.app localData

/-- The same counit recovers the entire local H family together with both original model endpoints. -/
theorem wholeRecovery_change :
    recoveryEquivalence.functor.map (recoveryEquivalence.inverse.map localCollapse) ≫
        (recoveryEquivalence.counitIso.app localData).hom =
      (recoveryEquivalence.counitIso.app localData).hom ≫ localCollapse :=
  frame_counit_arrow_square recoveryEquivalence localCollapse

end SheafPolynomialTwoThreeDescentExamples
end SHIGURE.PolynomialRealizations
