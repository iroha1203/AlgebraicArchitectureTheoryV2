import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraOnStack
import Formal.SHIGURE.Part2.Schemes.AffineAlgebraIdealQuotients
import Formal.SHIGURE.Part2.Schemes.FppfAlgebraDescent
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentAlgebraCoequalizers
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.WithTerminal.Cone

/-! # Actual quotients by Cartesian residual sources

A residual source remains a module with its original map to the ambient
algebra. The quotient is the coequalizer of its symmetric-algebra lift
and the zero lift, so its universal property kills the original source.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualAlgebra

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent
open CategoryTheory.Pseudofunctor

universe u

/-- The free-algebra adjunction turns the relation pair into annihilation
of the original module map. This calculation precedes all scheme instances. -/
private theorem adjoint_relation_iff
    {M A : Type*} [Category M] [HasZeroMorphisms M] [Category A]
    {L : M ⥤ A} {U : A ⥤ M} (adj : L ⊣ U)
    {E : M} {C D : A} (i : E ⟶ U.obj C) (f : C ⟶ D) :
    (adj.homEquiv E C).symm i ≫ f = (adj.homEquiv E C).symm 0 ≫ f ↔
      i ≫ U.map f = 0 := by
  constructor
  · intro h
    have hh := congrArg (adj.homEquiv E D) h
    simpa only [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, zero_comp] using hh
  · intro h
    apply (adj.homEquiv E D).injective
    simpa only [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, zero_comp] using h

/-- Small colimits of actual algebra sheaves are inherited from ring
colimits and sheafification; the universe is reduced explicitly. -/
private instance actualAlgebraSmallColimits (X : Scheme.{u}) :
    HasColimitsOfSize.{0, 0} (Under X.sheaf) := by
  haveI : HasColimitsOfSize.{u, u} CommRingCat.{u} := inferInstance
  haveI : HasColimitsOfSize.{u, u} (TopCat.Sheaf CommRingCat.{u} X) := by
    change HasColimitsOfSize.{u, u}
      (CategoryTheory.Sheaf (_root_.Opens.grothendieckTopology X) CommRingCat.{u})
    exact CategoryTheory.Sheaf.instHasColimitsOfSize
      (J := _root_.Opens.grothendieckTopology (X : TopCat)) (D := CommRingCat.{u})
  haveI : HasColimitsOfSize.{u, u} (Under X.sheaf) := inferInstance
  exact hasColimitsOfSizeShrink.{0, 0} (Under X.sheaf)

/-- The symmetric-algebra adjunction uses the explicit correspondence between
algebra maps and maps from the generating module. -/
private theorem symmetricAdjunction_homEquiv {X : Scheme.{u}}
    (E : X.Modules) (C : Under X.sheaf) :
    (SymmetricAlgebraSheaf.adjunction X).homEquiv E C =
      SymmetricAlgebraSheaf.homEquiv E C := by
  rw [SymmetricAlgebraSheaf.adjunction, Adjunction.mkOfHomEquiv_homEquiv]

variable {X : Scheme.{u}} (E : X.Modules) (C : Under X.sheaf)
  (i : E ⟶ algebraUnderlyingModule C)

/-- Relations are imposed on the actual sheaf of algebras. The source
module is retained; it is not replaced by its image. -/
def quotient : Under X.sheaf :=
  coequalizer (SymmetricAlgebraSheaf.lift E C i) (SymmetricAlgebraSheaf.lift E C 0)

/-- The original ambient algebra maps to the constructed quotient. -/
def quotientπ : C ⟶ quotient E C i :=
  coequalizer.π _ _

/-- The projection to the quotient by the source relation is an epimorphism
because it is the coequalizer projection. -/
instance quotientπ_epi : Epi (quotientπ E C i) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

/-- Equality of the two relation lifts is exactly annihilation of the source. -/
theorem relation_iff {D : Under X.sheaf} (f : C ⟶ D) :
    SymmetricAlgebraSheaf.lift E C i ≫ f = SymmetricAlgebraSheaf.lift E C 0 ≫ f ↔
      i ≫ (algebraUnderlyingFunctor X).map f = 0 :=
  by
    have h := adjoint_relation_iff (SymmetricAlgebraSheaf.adjunction X) i f
    simpa only [symmetricAdjunction_homEquiv, SymmetricAlgebraSheaf.homEquiv] using h

/-- The quotient kills the original source map, without a monicity hypothesis. -/
theorem quotientπ_kills : i ≫ (algebraUnderlyingFunctor X).map (quotientπ E C i) = 0 :=
  (relation_iff E C i _).mp (coequalizer.condition _ _)

/-- An actual algebra map killing the source descends through the quotient. -/
def descend {D : Under X.sheaf} (f : C ⟶ D)
    (h : i ≫ (algebraUnderlyingFunctor X).map f = 0) : quotient E C i ⟶ D :=
  coequalizer.desc f ((relation_iff E C i f).mpr h)

/-- Precomposing the descended map with the quotient projection recovers the
given algebra map that annihilates the source. -/
@[reassoc]
theorem quotientπ_descend {D : Under X.sheaf} (f : C ⟶ D)
    (h : i ≫ (algebraUnderlyingFunctor X).map f = 0) :
    quotientπ E C i ≫ descend E C i f h = f :=
  coequalizer.π_desc _ _

/-- Uniqueness follows from the actual coequalizer, rather than supplied
quotient transition or compatibility certificates. -/
theorem quotient_hom_ext {D : Under X.sheaf} {f g : quotient E C i ⟶ D}
    (h : quotientπ E C i ≫ f = quotientπ E C i ≫ g) : f = g :=
  coequalizer.hom_ext h

/-- Maps from the quotient are precisely actual ambient-algebra maps
annihilating the original source. -/
def quotientHomEquiv (D : Under X.sheaf) :
    (quotient E C i ⟶ D) ≃
      {f : C ⟶ D // i ≫ (algebraUnderlyingFunctor X).map f = 0} where
  toFun f := ⟨quotientπ E C i ≫ f, by
    rw [Functor.map_comp, ← Category.assoc, quotientπ_kills, zero_comp]⟩
  invFun f := descend E C i f.val f.property
  left_inv f := quotient_hom_ext E C i (quotientπ_descend E C i _ _)
  right_inv f := Subtype.ext (quotientπ_descend E C i _ _)

/-- The actual quotient algebra is quasi-coherent when the original
source and ambient algebra are quasi-coherent. -/
theorem quotient_quasiCoherent (sourceQC : IsQuasiCoherentModule E)
    (ambientQC : IsQuasiCoherentSheafAlgebra C) :
    IsQuasiCoherentSheafAlgebra (quotient E C i) := by
  unfold quotient
  exact isQuasiCoherentSheafAlgebra_coequalizer _ _
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E sourceQC) ambientQC

/-- A map preserving the original source relation induces an actual
quotient-algebra map; the source comparison need not be injective. -/
def map {E' : X.Modules} {D : Under X.sheaf} (j : E' ⟶ algebraUnderlyingModule D)
    (e : E ⟶ E') (f : C ⟶ D)
    (w : i ≫ (algebraUnderlyingFunctor X).map f = e ≫ j) :
    quotient E C i ⟶ quotient E' D j :=
  descend E C i (f ≫ quotientπ E' D j) (by
    rw [Functor.map_comp, ← Category.assoc, w, Category.assoc, quotientπ_kills, comp_zero])

/-- The induced quotient map intertwines the two quotient projections with
the given ambient algebra map. -/
@[reassoc]
theorem quotientπ_map {E' : X.Modules} {D : Under X.sheaf} (j : E' ⟶ algebraUnderlyingModule D)
    (e : E ⟶ E') (f : C ⟶ D)
    (w : i ≫ (algebraUnderlyingFunctor X).map f = e ≫ j) :
    quotientπ E C i ≫ map E C i j e f w = f ≫ quotientπ E' D j :=
  quotientπ_descend E C i _ _

/-- Quotient maps preserve the original identity maps. -/
theorem map_identity :
    map E C i i (𝟙 E) (𝟙 C) (by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact Category.comp_id i) = 𝟙 (quotient E C i) := by
  apply quotient_hom_ext E C i
  rw [quotientπ_map]
  simp

/-- Composition is reflected through the actual quotient epimorphism. -/
theorem map_comp {E' E'' : X.Modules} {D H : Under X.sheaf}
    (j : E' ⟶ algebraUnderlyingModule D) (k : E'' ⟶ algebraUnderlyingModule H)
    (e : E ⟶ E') (f : C ⟶ D) (e' : E' ⟶ E'') (f' : D ⟶ H)
    (w : i ≫ (algebraUnderlyingFunctor X).map f = e ≫ j)
    (w' : j ≫ (algebraUnderlyingFunctor X).map f' = e' ≫ k) :
    map E C i k (e ≫ e') (f ≫ f') (by
      rw [Functor.map_comp, ← Category.assoc, w, Category.assoc, w', ← Category.assoc]) =
      map E C i j e f w ≫ map E' D j k e' f' w' := by
  apply quotient_hom_ext E C i
  simp only [Category.assoc, quotientπ_map, quotientπ_map_assoc]

attribute [irreducible] quotient quotientπ

/-- A module adjunction whose right adjoint preserves zero retains zero
under its Hom equivalence. -/
private theorem adjunction_zero
    {M N : Type*} [Category M] [Category N] [HasZeroMorphisms M] [HasZeroMorphisms N]
    {L : M ⥤ N} {R : N ⥤ M} [R.PreservesZeroMorphisms] (adj : L ⊣ R)
    (A : M) (B : N) : adj.homEquiv A B 0 = 0 := by
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, comp_zero]

/-- Forgetting the actual direct-image algebra arrow retains its original
module arrow on every section. -/
private theorem underlying_directImage_eq {Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf}
    (g : A ⟶ (pushforwardAlgebra f).obj B) :
    (algebraUnderlyingFunctor X).map g = algebraUnderlyingDirectImageMap f g := by
  ext U x
  rfl

/-- The canonical comparison has exactly the original module-adjoint
provenance for every algebra arrow, without a quasi-coherence assumption. -/
private theorem carrierAdjoint {Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf} (g : (pullbackAlgebra f).obj A ⟶ B) :
    pullbackAlgebraUnderlyingMap f A ≫ (algebraUnderlyingFunctor Y).map g =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
        ((algebraUnderlyingFunctor X).map ((pullbackAlgebraAdjunction f).homEquiv A B g)) := by
  have h := algebraAdjoint_underlying f ((pullbackAlgebraAdjunction f).homEquiv A B g)
  rw [Equiv.symm_apply_apply, ← underlying_directImage_eq] at h
  exact h

/-- The pulled-back relation retains the full module pullback source. -/
def pullbackSourceMap {Y : Scheme.{u}} (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj E ⟶
      algebraUnderlyingModule ((pullbackAlgebra f).obj C) :=
  (Scheme.Modules.pullback f).map i ≫ pullbackAlgebraUnderlyingMap f C

/-- Annihilation of the original source and of its full pullback correspond
under the actual algebra adjunction. No flatness or monicity is used. -/
theorem pullback_annihilation_iff {Y : Scheme.{u}} (f : Y ⟶ X)
    {D : Under Y.sheaf} (g : (pullbackAlgebra f).obj C ⟶ D) :
    pullbackSourceMap E C i f ≫ (algebraUnderlyingFunctor Y).map g = 0 ↔
      i ≫ (algebraUnderlyingFunctor X).map ((pullbackAlgebraAdjunction f).homEquiv C D g) = 0 := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hn : adj.homEquiv E (algebraUnderlyingModule D)
      (pullbackSourceMap E C i f ≫ (algebraUnderlyingFunctor Y).map g) =
    i ≫ (algebraUnderlyingFunctor X).map ((pullbackAlgebraAdjunction f).homEquiv C D g) := by
    unfold pullbackSourceMap
    rw [Category.assoc, carrierAdjoint, adj.homEquiv_naturality_left]
    exact congrArg
      (fun k : algebraUnderlyingModule C ⟶
        (Scheme.Modules.pushforward f).obj (algebraUnderlyingModule D) => i ≫ k)
      ((adj.homEquiv (algebraUnderlyingModule C) (algebraUnderlyingModule D)).apply_symm_apply _)
  have hz : adj.homEquiv E (algebraUnderlyingModule D) 0 = 0 := adjunction_zero adj _ _
  constructor
  · intro h
    have hh := congrArg (adj.homEquiv E (algebraUnderlyingModule D)) h
    rw [hn, hz] at hh
    exact hh
  · intro h
    apply (adj.homEquiv E (algebraUnderlyingModule D)).injective
    rw [hn, h, hz]

/-- A natural carrier comparison preserves annihilation when the module
pullback preserves zero. All functors are abstract in this calculation. -/
private theorem comparison_preserves_annihilation
    {A M B N : Type*} [Category A] [Category M] [Category B] [Category N]
    [HasZeroMorphisms M] [HasZeroMorphisms N]
    (L : M ⥤ N) [L.PreservesZeroMorphisms] (U : A ⥤ M) (V : A ⥤ B) (U' : B ⥤ N)
    (κ : U ⋙ L ⟶ V ⋙ U') {E : M} {C D : A}
    (i : E ⟶ U.obj C) (q : C ⟶ D) (h : i ≫ U.map q = 0) :
    (L.map i ≫ κ.app C) ≫ U'.map (V.map q) = 0 := by
  have hn : L.map (U.map q) ≫ κ.app D = κ.app C ≫ U'.map (V.map q) := κ.naturality q
  rw [Category.assoc, ← hn, ← Category.assoc,
    ← L.map_comp, h, CategoryTheory.Functor.map_zero, zero_comp]

/-- Pulling back the original quotient map kills the full pulled-back source. -/
theorem pullback_quotientπ_kills {Y : Scheme.{u}} (f : Y ⟶ X) :
    pullbackSourceMap E C i f ≫
      (algebraUnderlyingFunctor Y).map ((pullbackAlgebra f).map (quotientπ E C i)) = 0 :=
  comparison_preserves_annihilation (Scheme.Modules.pullback f) (algebraUnderlyingFunctor X)
    (pullbackAlgebra f) (algebraUnderlyingFunctor Y) (pullbackAlgebraUnderlyingComparison f)
    i (quotientπ E C i) (quotientπ_kills E C i)

/-- The comparison to the quotient of the full pulled-back source is
constructed by the two actual adjunctions and quotient universal property. -/
def pullbackComparison {Y : Scheme.{u}} (f : Y ⟶ X) :
    (pullbackAlgebra f).obj (quotient E C i) ⟶
      quotient ((Scheme.Modules.pullback f).obj E) ((pullbackAlgebra f).obj C)
        (pullbackSourceMap E C i f) := by
  let E' := (Scheme.Modules.pullback f).obj E
  let C' := (pullbackAlgebra f).obj C
  let i' := pullbackSourceMap E C i f
  let Q' := quotient E' C' i'
  let p := quotientπ E' C' i'
  let adj := pullbackAlgebraAdjunction f
  exact (adj.homEquiv (quotient E C i) Q').symm
    (descend E C i (adj.homEquiv C Q' p)
      ((pullback_annihilation_iff E C i f p).mp (quotientπ_kills E' C' i')))

/-- The constructed comparison retains the original pulled-back quotient map. -/
@[reassoc]
theorem pullback_quotientπ_comparison {Y : Scheme.{u}} (f : Y ⟶ X) :
    (pullbackAlgebra f).map (quotientπ E C i) ≫ pullbackComparison E C i f =
      quotientπ ((Scheme.Modules.pullback f).obj E) ((pullbackAlgebra f).obj C)
        (pullbackSourceMap E C i f) := by
  apply ((pullbackAlgebraAdjunction f).homEquiv C _).injective
  rw [Adjunction.homEquiv_naturality_left]
  unfold pullbackComparison
  rw [Equiv.apply_symm_apply]
  exact quotientπ_descend E C i _ _

/-- The inverse comparison is obtained by factoring the actual pulled-back
quotient map; it is not supplied as independent data. -/
def pullbackInverse {Y : Scheme.{u}} (f : Y ⟶ X) :
    quotient ((Scheme.Modules.pullback f).obj E) ((pullbackAlgebra f).obj C)
        (pullbackSourceMap E C i f) ⟶
      (pullbackAlgebra f).obj (quotient E C i) :=
  descend _ _ _ ((pullbackAlgebra f).map (quotientπ E C i)) (pullback_quotientπ_kills E C i f)

/-- The map from the quotient of the pulled-back source to the pulled-back
quotient recovers the pulled-back projection after precomposition. -/
@[reassoc]
theorem quotientπ_pullbackInverse {Y : Scheme.{u}} (f : Y ⟶ X) :
    quotientπ ((Scheme.Modules.pullback f).obj E) ((pullbackAlgebra f).obj C)
        (pullbackSourceMap E C i f) ≫ pullbackInverse E C i f =
      (pullbackAlgebra f).map (quotientπ E C i) :=
  quotientπ_descend _ _ _ _ _

/-- Quotienting by the original source commutes with every actual scheme
pullback, without flatness, monicity, or finiteness assumptions. -/
def pullbackIso {Y : Scheme.{u}} (f : Y ⟶ X) :
    (pullbackAlgebra f).obj (quotient E C i) ≅
      quotient ((Scheme.Modules.pullback f).obj E) ((pullbackAlgebra f).obj C)
        (pullbackSourceMap E C i f) where
  hom := pullbackComparison E C i f
  inv := pullbackInverse E C i f
  hom_inv_id := by
    letI : (pullbackAlgebra f).PreservesEpimorphisms :=
      CategoryTheory.Functor.preservesEpimorphisms_of_adjunction (pullbackAlgebraAdjunction f)
    apply (cancel_epi ((pullbackAlgebra f).map (quotientπ E C i))).1
    rw [← Category.assoc, pullback_quotientπ_comparison, quotientπ_pullbackInverse, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (quotientπ ((Scheme.Modules.pullback f).obj E) ((pullbackAlgebra f).obj C)
      (pullbackSourceMap E C i f))).1
    rw [← Category.assoc, quotientπ_pullbackInverse, pullback_quotientπ_comparison, Category.comp_id]

/-- Inverse source and algebra isomorphisms preserve the same relation. -/
private theorem inverse_source_square
    {M A : Type*} [Category M] [Category A] (U : A ⥤ M)
    {E E' : M} {C D : A} (e : E ≅ E') (f : C ≅ D)
    (i : E ⟶ U.obj C) (j : E' ⟶ U.obj D)
    (w : i ≫ U.map f.hom = e.hom ≫ j) :
    j ≫ U.map f.inv = e.inv ≫ i := by
  calc
    j ≫ U.map f.inv = e.inv ≫ (e.hom ≫ j) ≫ U.map f.inv := by simp
    _ = e.inv ≫ (i ≫ U.map f.hom) ≫ U.map f.inv := by rw [w]
    _ = e.inv ≫ i := by
      simp only [Category.assoc, ← U.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.comp_id]

/-- Source-preserving isomorphisms induce an actual quotient isomorphism.
The inverse relation and inverse algebra map are derived from the originals. -/
def mapIso {E' : X.Modules} {D : Under X.sheaf}
    (j : E' ⟶ algebraUnderlyingModule D) (e : E ≅ E') (f : C ≅ D)
    (w : i ≫ (algebraUnderlyingFunctor X).map f.hom = e.hom ≫ j) :
    quotient E C i ≅ quotient E' D j where
  hom := map E C i j e.hom f.hom w
  inv := map E' D j i e.inv f.inv (inverse_source_square (algebraUnderlyingFunctor X) e f i j w)
  hom_inv_id := by
    apply quotient_hom_ext E C i
    rw [← Category.assoc, quotientπ_map, Category.assoc, quotientπ_map,
      Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply quotient_hom_ext E' D j
    rw [← Category.assoc, quotientπ_map, Category.assoc, quotientπ_map,
      Iso.inv_hom_id_assoc, Category.comp_id]

/-- A source-preserving isomorphism pair gives an invertible quotient map. -/
instance map_isIso {E' : X.Modules} {D : Under X.sheaf}
    (j : E' ⟶ algebraUnderlyingModule D) (e : E ⟶ E') (f : C ⟶ D)
    [IsIso e] [IsIso f] (w : i ≫ (algebraUnderlyingFunctor X).map f = e ≫ j) :
    IsIso (map E C i j e f w) :=
  (mapIso E C i j (asIso e) (asIso f) w).isIso_hom

section Stack

universe a b

variable {F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{a,b}}

/-- The ambient transition, in its original actual pullback form. -/
def algebraMate (ambient : QuasiCoherentAlgebraOnStack F)
    {S T : CoGrothendieck F} (f : S ⟶ T) :
    (pullbackAlgebra f.base).obj (ambient.algebra T).algebraSheaf ⟶
      (ambient.algebra S).algebraSheaf :=
  ((pullbackAlgebraAdjunction f.base).homEquiv _ _).symm (ambient.transition f)

/-- The pullback-adjunction correspondence sends the ambient algebra mate
back to the given stack transition. -/
theorem algebraMate_homEquiv (ambient : QuasiCoherentAlgebraOnStack F)
    {S T : CoGrothendieck F} (f : S ⟶ T) :
    (pullbackAlgebraAdjunction f.base).homEquiv _ _ (algebraMate ambient f) =
      ambient.transition f :=
  Equiv.apply_symm_apply _ _

/-- Genuine source data consist of the original Cartesian module and
its natural map to the ambient algebra. Quotient objects, transitions,
coherence, and Cartesian comparison are outputs, not fields. -/
structure CartesianSourceData (ambient : QuasiCoherentAlgebraOnStack F) where
  source : ModuleOnStackData F
  quasiCoherent : source.IsQuasiCoherent
  cartesian : source.IsCartesian
  inclusion (T : CoGrothendieck F) :
    source.module T ⟶ algebraUnderlyingModule (ambient.algebra T).algebraSheaf
  natural {S T : CoGrothendieck F} (f : S ⟶ T) :
    pullbackSourceMap (source.module T) (ambient.algebra T).algebraSheaf (inclusion T) f.base ≫
        (algebraUnderlyingFunctor S.base).map (algebraMate ambient f) =
      source.transition f ≫ inclusion S

/-- A commuting source square carries annihilation of the target source
through the ambient algebra map to annihilation of the original source. -/
private theorem kills_after_square
    {A M : Type*} [Category A] [Category M] [HasZeroMorphisms M]
    (U : A ⥤ M) {E E' : M} {C D H : A}
    (i : E ⟶ U.obj C) (j : E' ⟶ U.obj D) (e : E ⟶ E') (f : C ⟶ D) (q : D ⟶ H)
    (w : i ≫ U.map f = e ≫ j) (h : j ≫ U.map q = 0) :
    i ≫ U.map (f ≫ q) = 0 := by
  rw [U.map_comp, ← Category.assoc, w, Category.assoc, h, comp_zero]

/-- A quotient's identity constraint is forced by the ambient one and
its epimorphic projection. -/
private theorem transition_identity_of_projection
    {A : Type*} [Category A] (P : A ⥤ A) (ε : P ≅ 𝟭 A)
    {C Q : A} (π : C ⟶ Q) [Epi π] (a : C ⟶ P.obj C) (q : Q ⟶ P.obj Q)
    (normal : π ≫ q = a ≫ P.map π) (identity : a = ε.inv.app C) : q = ε.inv.app Q := by
  apply (cancel_epi π).1
  rw [normal, identity]
  exact (ε.inv.naturality π).symm

/-- Quotient transition composition is proved with arbitrary functors
and objects, before inserting any closed stack or coequalizer data. -/
private theorem transition_comp_of_projection
    {A B C : Type*} [Category A] [Category B] [Category C]
    (P : B ⥤ A) (Q : C ⥤ B) (R : C ⥤ A) (ε : Q ⋙ P ≅ R)
    {A₀ : A} {A₁ : B} {A₂ : C} {B₀ : A} {B₁ : B} {B₂ : C}
    (π₀ : A₀ ⟶ B₀) (π₁ : A₁ ⟶ B₁) (π₂ : A₂ ⟶ B₂) [Epi π₀]
    (a₀₁ : A₀ ⟶ P.obj A₁) (a₁₂ : A₁ ⟶ Q.obj A₂) (a₀₂ : A₀ ⟶ R.obj A₂)
    (b₀₁ : B₀ ⟶ P.obj B₁) (b₁₂ : B₁ ⟶ Q.obj B₂) (b₀₂ : B₀ ⟶ R.obj B₂)
    (h₀₁ : π₀ ≫ b₀₁ = a₀₁ ≫ P.map π₁) (h₁₂ : π₁ ≫ b₁₂ = a₁₂ ≫ Q.map π₂)
    (h₀₂ : π₀ ≫ b₀₂ = a₀₂ ≫ R.map π₂)
    (composition : a₀₂ = a₀₁ ≫ P.map a₁₂ ≫ ε.hom.app A₂) :
    b₀₂ = b₀₁ ≫ P.map b₁₂ ≫ ε.hom.app B₂ := by
  have he : ε.hom.app A₂ ≫ R.map π₂ = P.map (Q.map π₂) ≫ ε.hom.app B₂ :=
    (ε.hom.naturality π₂).symm
  apply (cancel_epi π₀).1
  symm
  calc
    π₀ ≫ (b₀₁ ≫ P.map b₁₂ ≫ ε.hom.app B₂) =
        (π₀ ≫ b₀₁) ≫ P.map b₁₂ ≫ ε.hom.app B₂ := by simp only [Category.assoc]
    _ = (a₀₁ ≫ P.map π₁) ≫ P.map b₁₂ ≫ ε.hom.app B₂ := by rw [h₀₁]
    _ = a₀₁ ≫ P.map (π₁ ≫ b₁₂) ≫ ε.hom.app B₂ := by
      rw [P.map_comp]
      simp only [Category.assoc]
    _ = a₀₁ ≫ P.map (a₁₂ ≫ Q.map π₂) ≫ ε.hom.app B₂ := by rw [h₁₂]
    _ = a₀₁ ≫ P.map a₁₂ ≫ P.map (Q.map π₂) ≫ ε.hom.app B₂ := by
      rw [P.map_comp]
      simp only [Category.assoc]
    _ = a₀₁ ≫ P.map a₁₂ ≫ ε.hom.app A₂ ≫ R.map π₂ := by rw [← he]
    _ = a₀₂ ≫ R.map π₂ := by rw [composition]; simp only [Category.assoc]
    _ = π₀ ≫ b₀₂ := h₀₂.symm

/-- Adjunction carries the original projection square to its actual
pullback square, before specializing the quotient objects. -/
private theorem mate_projection_square
    {A B : Type*} [Category A] [Category B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    {C Q : A} {D S : B} (π : C ⟶ Q) (ρ : D ⟶ S)
    (a : C ⟶ R.obj D) (q : Q ⟶ R.obj S) (normal : π ≫ q = a ≫ R.map ρ) :
    L.map π ≫ (adj.homEquiv Q S).symm q = (adj.homEquiv C D).symm a ≫ ρ := by
  calc
    L.map π ≫ (adj.homEquiv Q S).symm q = (adj.homEquiv C S).symm (π ≫ q) :=
      (adj.homEquiv_naturality_left_symm π q).symm
    _ = (adj.homEquiv C S).symm (a ≫ R.map ρ) := congrArg (adj.homEquiv C S).symm normal
    _ = (adj.homEquiv C D).symm a ≫ ρ := adj.homEquiv_naturality_right_symm a ρ

/-- Transport of an actual projection square through reconstruction
isomorphisms, with all categories and objects abstract. -/
private theorem projection_transport_square
    {A B : Type*} [Category A] [Category B] (P : B ⥤ A)
    {C Q Q' : A} {D S S' : B} (e : Q' ≅ Q) (d : S' ≅ S)
    (π : C ⟶ Q) (ρ : D ⟶ S) (a : C ⟶ P.obj D) (q : Q ⟶ P.obj S)
    (normal : π ≫ q = a ≫ P.map ρ) :
    (π ≫ e.inv) ≫ (e.hom ≫ q ≫ P.map d.inv) = a ≫ P.map (ρ ≫ d.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, normal, P.map_comp, Category.assoc]

namespace CartesianSourceData

variable {ambient : QuasiCoherentAlgebraOnStack F} (D : CartesianSourceData ambient)

/-- Every test object receives the actual quotient of its original source. -/
def sheaf (T : CoGrothendieck F) : Under T.base.sheaf :=
  quotient (D.source.module T) (ambient.algebra T).algebraSheaf (D.inclusion T)

/-- The actual ambient algebra projects to the constructed test quotient. -/
def π (T : CoGrothendieck F) : (ambient.algebra T).algebraSheaf ⟶ D.sheaf T :=
  quotientπ _ _ _

/-- On each test object, the ambient algebra projection to the quotient
constructed from the supplied Cartesian source data is epimorphic. -/
instance π_epi (T : CoGrothendieck F) : Epi (D.π T) :=
  inferInstanceAs (Epi (quotientπ _ _ _))

/-- An ambient transition followed by the local quotient map kills the
original source, by its natural square and the actual adjunction. -/
private theorem transition_kills {S T : CoGrothendieck F} (f : S ⟶ T) :
    D.inclusion T ≫ (algebraUnderlyingFunctor T.base).map
      (ambient.transition f ≫ (pushforwardAlgebra f.base).map (D.π S)) = 0 := by
  let g := algebraMate ambient f ≫ D.π S
  have hpb := kills_after_square (algebraUnderlyingFunctor S.base)
    (pullbackSourceMap (D.source.module T) (ambient.algebra T).algebraSheaf (D.inclusion T) f.base)
    (D.inclusion S) (D.source.transition f) (algebraMate ambient f) (D.π S)
    (D.natural f) (quotientπ_kills _ _ _)
  have h := (pullback_annihilation_iff _ _ _ f.base g).mp hpb
  have hn : (pullbackAlgebraAdjunction f.base).homEquiv _ _ g =
      ambient.transition f ≫ (pushforwardAlgebra f.base).map (D.π S) := by
    change (pullbackAlgebraAdjunction f.base).homEquiv _ _ (algebraMate ambient f ≫ D.π S) = _
    rw [Adjunction.homEquiv_naturality_right, algebraMate_homEquiv]
  rw [hn] at h
  exact h

/-- All quotient transitions are descended from the original ambient maps. -/
def transition {S T : CoGrothendieck F} (f : S ⟶ T) :
    D.sheaf T ⟶ (pushforwardAlgebra f.base).obj (D.sheaf S) :=
  descend _ _ _ (ambient.transition f ≫ (pushforwardAlgebra f.base).map (D.π S))
    (D.transition_kills f)

/-- The generated quotient transition retains the original functions map. -/
@[reassoc]
theorem π_transition {S T : CoGrothendieck F} (f : S ⟶ T) :
    D.π T ≫ D.transition f = ambient.transition f ≫ (pushforwardAlgebra f.base).map (D.π S) :=
  quotientπ_descend _ _ _ _ _

/-- Identity of the generated quotient transitions is proved from the ambient identity. -/
theorem transition_identity (T : CoGrothendieck F) :
    D.transition (𝟙 T) = (pushforwardAlgebraId T.base).inv.app (D.sheaf T) :=
  transition_identity_of_projection (pushforwardAlgebra (𝟙 T.base)) (pushforwardAlgebraId T.base)
    (D.π T) (ambient.transition (𝟙 T)) (D.transition (𝟙 T))
    (D.π_transition (𝟙 T)) (ambient.transition_id T)

/-- Composition of quotient transitions is proved through the actual quotient epimorphism. -/
theorem transition_comp {R S T : CoGrothendieck F} (f : R ⟶ S) (g : S ⟶ T) :
    D.transition (f ≫ g) =
      D.transition g ≫ (pushforwardAlgebra g.base).map (D.transition f) ≫
        (pushforwardAlgebraComp g.base f.base).hom.app (D.sheaf R) :=
  transition_comp_of_projection (pushforwardAlgebra g.base) (pushforwardAlgebra f.base)
    (pushforwardAlgebra (f.base ≫ g.base)) (pushforwardAlgebraComp g.base f.base)
    (D.π T) (D.π S) (D.π R) (ambient.transition g) (ambient.transition f)
    (ambient.transition (f ≫ g)) (D.transition g) (D.transition f) (D.transition (f ≫ g))
    (D.π_transition g) (D.π_transition f) (D.π_transition (f ≫ g)) (ambient.transition_comp f g)

/-- The generated test transition in its actual adjoint pullback form. -/
def mate {S T : CoGrothendieck F} (f : S ⟶ T) :
    (pullbackAlgebra f.base).obj (D.sheaf T) ⟶ D.sheaf S :=
  ((pullbackAlgebraAdjunction f.base).homEquiv _ _).symm (D.transition f)

/-- The actual mate retains the ambient map followed by its original quotient. -/
@[reassoc]
theorem pullbackπ_mate {S T : CoGrothendieck F} (f : S ⟶ T) :
    (pullbackAlgebra f.base).map (D.π T) ≫ D.mate f = algebraMate ambient f ≫ D.π S :=
  mate_projection_square (pullbackAlgebraAdjunction f.base) (D.π T) (D.π S)
    (ambient.transition f) (D.transition f) (D.π_transition f)

/-- Pullback followed by the source-preserving quotient map is constructed
from the original source transition and original ambient algebra mate. -/
def pullbackTransition {S T : CoGrothendieck F} (f : S ⟶ T) :
    (pullbackAlgebra f.base).obj (D.sheaf T) ⟶ D.sheaf S :=
  (pullbackIso (D.source.module T) (ambient.algebra T).algebraSheaf (D.inclusion T) f.base).hom ≫
    map ((Scheme.Modules.pullback f.base).obj (D.source.module T))
      ((pullbackAlgebra f.base).obj (ambient.algebra T).algebraSheaf)
      (pullbackSourceMap (D.source.module T) (ambient.algebra T).algebraSheaf (D.inclusion T) f.base)
      (D.inclusion S) (D.source.transition f) (algebraMate ambient f) (D.natural f)

/-- Projection normalization of the independently constructed pullback transition. -/
@[reassoc]
theorem π_pullbackTransition {S T : CoGrothendieck F} (f : S ⟶ T) :
    (pullbackAlgebra f.base).map (D.π T) ≫ D.pullbackTransition f =
      algebraMate ambient f ≫ D.π S := by
  have hp : (pullbackAlgebra f.base).map (D.π T) ≫
      (pullbackIso (D.source.module T) (ambient.algebra T).algebraSheaf (D.inclusion T) f.base).hom =
    quotientπ ((Scheme.Modules.pullback f.base).obj (D.source.module T))
      ((pullbackAlgebra f.base).obj (ambient.algebra T).algebraSheaf)
      (pullbackSourceMap (D.source.module T) (ambient.algebra T).algebraSheaf (D.inclusion T) f.base) :=
    pullback_quotientπ_comparison _ _ _ _
  unfold pullbackTransition
  rw [← Category.assoc, hp]
  exact quotientπ_map _ _ _ _ _ _ _

/-- The generated adjoint transition equals its constructed pullback form
by the actual epimorphic pulled-back projection. -/
theorem mate_eq_pullbackTransition {S T : CoGrothendieck F} (f : S ⟶ T) :
    D.mate f = D.pullbackTransition f := by
  letI : (pullbackAlgebra f.base).PreservesEpimorphisms :=
    CategoryTheory.Functor.preservesEpimorphisms_of_adjunction (pullbackAlgebraAdjunction f.base)
  apply (cancel_epi ((pullbackAlgebra f.base).map (D.π T))).1
  exact (D.pullbackπ_mate f).trans (D.π_pullbackTransition f).symm

/-- An invertible ambient mate and original Cartesian source yield an
invertible quotient transition. No quotient-isomorphism certificate is supplied. -/
theorem pullbackTransition_isIso {S T : CoGrothendieck F} (f : S ⟶ T)
    [IsIso (algebraMate ambient f)] : IsIso (D.pullbackTransition f) := by
  letI : IsIso (D.source.transition f) := D.cartesian f
  unfold pullbackTransition
  infer_instance

/-- The quotient transition mate is invertible when the ambient mate is
invertible, using the Cartesian source and the constructed pullback quotient. -/
theorem mate_isIso {S T : CoGrothendieck F} (f : S ⟶ T)
    [IsIso (algebraMate ambient f)] : IsIso (D.mate f) := by
  rw [D.mate_eq_pullbackTransition f]
  exact D.pullbackTransition_isIso f

/-- Cartesianity of the quotient on every actual scheme test follows
from the constructed pullback comparison and original source and ambient data. -/
theorem transition_cartesian {S T : Scheme.{u}} (f : S ⟶ T) (N : F.obj (.mk (op T))) :
    IsIso (((pullbackAlgebraAdjunction f).homEquiv (D.sheaf ⟨T, N⟩)
      (D.sheaf (CoGrothendieck.domainCartesianLift N f))).symm
        (D.transition (CoGrothendieck.cartesianLift N f))) := by
  haveI : IsIso (algebraMate ambient (CoGrothendieck.cartesianLift N f)) := ambient.cartesian f N
  exact D.mate_isIso (CoGrothendieck.cartesianLift N f)

/-- Each constructed actual test quotient is quasi-coherent. -/
theorem sheaf_quasiCoherent (T : CoGrothendieck F) : IsQuasiCoherentSheafAlgebra (D.sheaf T) :=
  quotient_quasiCoherent _ _ _ (D.quasiCoherent T) (ambient.algebra T).algebraSheaf_quasiCoherent

/-- The Cartesian QC quotient algebra is constructed from the original
source and its map. Every transition and coherence proof has been derived. -/
def quotientAlgebra : QuasiCoherentAlgebraOnStack F :=
  QuasiCoherentAlgebraOnStack.ofSheaves (D.sheaf) (D.sheaf_quasiCoherent)
    (fun f => D.transition f) (D.transition_identity) (fun f g => D.transition_comp f g)
    (fun f N => D.transition_cartesian f N)

/-- Reconstruction retains the actual coequalizer algebra on each test. -/
def sheafIso (T : CoGrothendieck F) :
    (D.quotientAlgebra.algebra T).algebraSheaf ≅ D.sheaf T :=
  QuasiCoherentAlgebra.ofSheaf_algebraSheafIso (D.sheaf T) (D.sheaf_quasiCoherent T)

/-- The original ambient algebra maps to the actual reconstructed quotient. -/
def projection (T : CoGrothendieck F) :
    (ambient.algebra T).algebraSheaf ⟶ (D.quotientAlgebra.algebra T).algebraSheaf :=
  D.π T ≫ (D.sheafIso T).inv

/-- Forward component of reconstructed transitions, kept opaque for later
applications to specific residual sources. -/
theorem quotientAlgebra_transition {S T : CoGrothendieck F} (f : S ⟶ T) :
    D.quotientAlgebra.transition f =
      (D.sheafIso T).hom ≫ D.transition f ≫ (pushforwardAlgebra f.base).map (D.sheafIso S).inv := rfl

/-- The actual quotient map is natural for every original test arrow. -/
theorem projection_natural {S T : CoGrothendieck F} (f : S ⟶ T) :
    D.projection T ≫ D.quotientAlgebra.transition f =
      ambient.transition f ≫ (pushforwardAlgebra f.base).map (D.projection S) := by
  rw [D.quotientAlgebra_transition f]
  exact projection_transport_square (pushforwardAlgebra f.base)
    (D.sheafIso T) (D.sheafIso S) (D.π T) (D.π S)
    (ambient.transition f) (D.transition f) (D.π_transition f)

/-- Sections of the constructed Cartesian quotient are exactly original
ambient sections annihilating the original residual source. -/
def sectionsEquiv {T : Scheme.{u}} (N : F.obj (.mk (op T))) :
    D.quotientAlgebra.sections N ≃
      {s : ambient.sections N // D.inclusion ⟨T, N⟩ ≫ (algebraUnderlyingFunctor T).map s = 0} :=
  (D.sheafIso ⟨T, N⟩).homFromEquiv.trans
    (quotientHomEquiv (D.source.module ⟨T, N⟩) (ambient.algebra ⟨T, N⟩).algebraSheaf
      (D.inclusion ⟨T, N⟩) (Under.mk (𝟙 T.sheaf)))

/-- The section equivalence uses the original actual quotient projection. -/
theorem sectionsEquiv_apply {T : Scheme.{u}} (N : F.obj (.mk (op T)))
    (s : D.quotientAlgebra.sections N) :
    (D.sectionsEquiv N s).val = D.projection ⟨T, N⟩ ≫ s := by
  change D.π ⟨T, N⟩ ≫ ((D.sheafIso ⟨T, N⟩).inv ≫ s) =
    (D.π ⟨T, N⟩ ≫ (D.sheafIso ⟨T, N⟩).inv) ≫ s
  exact (Category.assoc _ _ _).symm

end CartesianSourceData

end Stack

end SHIGURE.StackQuantities.ResidualAlgebra
