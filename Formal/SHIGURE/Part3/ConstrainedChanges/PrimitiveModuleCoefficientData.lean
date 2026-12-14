import Formal.SHIGURE.Part2.Descent.ExtensionAlgebraTensor
import Formal.SHIGURE.Part3.ConstrainedChanges.PointedCoefficientFamily
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor

/-! # The based regular module under coefficient extension

The basis of the regular module identifies it with the coefficient extension
of the integer module. Conjugating the coefficient point by these basis
isomorphisms compares regular modules along every integer-algebra morphism.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveModuleCoefficients

open CategoryTheory

/-- The weak action of integer-algebra maps by extension of scalars. -/
abbrev moduleFamily :=
  restrictRingCoefficientFamily (R := ℤ) CommRingCat.moduleCatExtendScalarsPseudofunctor.{0}

/-- The based rank-one realization in the fiber of a coefficient algebra. -/
abbrev regular (R : CommAlgCat.{0} ℤ) : ModuleCat R := ModuleCat.of R R

/-- Identify scalar extension of a rank-one regular module using its standard basis. -/
private def regularBaseIso (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    ModuleCat.of A A ≅ (ModuleCat.extendScalars (algebraMap k A)).obj (ModuleCat.of k k) :=
  (TensorProduct.AlgebraTensorModule.rid k A A).toModuleIso.symm ≪≫
    (CoefficientDescent.extendScalarsTensorIso (B := A) (ModuleCat.of k k)).symm

/-- The standard basis identifies the regular module with extension from the integer point. -/
def basisIso (R : CommAlgCat.{0} ℤ) :
    regular R ≅ (moduleFamily.map (coefficientStructureMap R).toLoc).toFunctor.obj
      (ModuleCat.of ℤ ℤ) :=
  regularBaseIso ℤ R

/-- The comparison for based regular modules is induced by the coefficient point. -/
def scalarIso {R S : CommAlgCat.{0} ℤ} (f : R ⟶ S) :
    regular S ≅ (moduleFamily.map f.toLoc).toFunctor.obj (regular R) :=
  basisIso S ≪≫ coefficientRealizationComparison moduleFamily (ModuleCat.of ℤ ℤ) f ≪≫
    (moduleFamily.map f.toLoc).toFunctor.mapIso (basisIso R).symm

/-- A scalar is read as its multiplication endomorphism of the regular module. -/
def scalarState (R : CommAlgCat.{0} ℤ) (t : R) : regular R ⟶ regular R :=
  ModuleCat.ofHom (t • LinearMap.id : R →ₗ[R] R)

/-- Reading the scalar one gives the identity of the original regular module. -/
theorem scalarState_one (R : CommAlgCat.{0} ℤ) :
    scalarState R 1 = 𝟙 (regular R) := by
  simp only [scalarState, one_smul]
  rfl

/-- Extension carries every scalar multiple of the identity to its image scalar.
On the generators this is linearity of the scalar-extension unit. -/
private theorem extend_scalar {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars f).map (t • 𝟙 M) = f t • 𝟙 ((ModuleCat.extendScalars f).obj M) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom.map_smul t x

/-- For the rule transport of Definition 8.1, compare scalar actions along any
linear map into the extended module. Linearity suffices before choosing bases. -/
private theorem scalar_comparison_comm {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (M : ModuleCat.{0} R) (N : ModuleCat.{0} S)
    (u : N ⟶ (ModuleCat.extendScalars f).obj M) :
    (f t • 𝟙 N) ≫ u = u ≫ (ModuleCat.extendScalars f).map (t • 𝟙 M) := by
  rw [extend_scalar]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => u.hom.map_smul (f t) x

/-- In the regular module example of rule transport under Definition 8.1, specialize
the scalar square to the comparison obtained from the two standard bases. -/
theorem scalarState_square {R S : CommAlgCat.{0} ℤ} (f : R ⟶ S) (t : R) :
    scalarState S (f.hom t) ≫ (scalarIso f).hom =
      (scalarIso f).hom ≫ (moduleFamily.map f.toLoc).toFunctor.map (scalarState R t) :=
  scalar_comparison_comm f.hom.toRingHom t (regular R) (regular S) (scalarIso f).hom

/-- Conjugating a point comparison by the chosen bases preserves its unit equation. -/
private theorem conjugate_unit {C : Type*} [Category C] {F : C ⥤ C} (η : F ⟶ 𝟭 C)
    {A A' : C} (j : A ≅ A') (q : A' ≅ F.obj A') (hq : q.hom ≫ η.app A' = 𝟙 A') :
    (j ≪≫ q ≪≫ F.mapIso j.symm).hom ≫ η.app A = 𝟙 A := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [η.naturality j.inv, ← Category.assoc q.hom, hq]
  simp

/-- The based comparison respects the unit of the original module pseudofunctor. -/
theorem scalarIso_unit (R : CommAlgCat.{0} ℤ) :
    (scalarIso (𝟙 R)).hom ≫ (moduleFamily.mapId ⟨R⟩).hom.toNatTrans.app (regular R) =
      𝟙 (regular R) := by
  apply conjugate_unit _ (basisIso R) (coefficientRealizationComparison moduleFamily (ModuleCat.of ℤ ℤ) _)
  exact (coefficientRealizationPoint moduleFamily (ModuleCat.of ℤ ℤ)).unit R ⟨PUnit.unit⟩

/-- Conjugating composable point comparisons preserves their composition equation. -/
private theorem conjugate_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ E} {FG : C ⥤ E} (η : FG ⟶ F ⋙ G)
    {A A' : C} {B B' : D} {Z Z' : E} (ja : A ≅ A') (jb : B ≅ B') (jz : Z ≅ Z')
    (qf : B' ≅ F.obj A') (qg : Z' ≅ G.obj B') (qfg : Z' ≅ FG.obj A')
    (hq : qfg.hom ≫ η.app A' = qg.hom ≫ G.map qf.hom) :
    (jz ≪≫ qfg ≪≫ FG.mapIso ja.symm).hom ≫ η.app A =
      (jz ≪≫ qg ≪≫ G.mapIso jb.symm).hom ≫ G.map (jb ≪≫ qf ≪≫ F.mapIso ja.symm).hom := by
  have cancel : G.map jb.inv ≫ G.map (jb.hom ≫ qf.hom ≫ F.map ja.inv) =
      G.map qf.hom ≫ G.map (F.map ja.inv) := by
    rw [← G.map_comp, Iso.inv_hom_id_assoc, G.map_comp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [cancel, η.naturality ja.inv, ← Category.assoc qfg.hom, hq]
  simp only [Category.assoc, Functor.comp_map]

/-- Successive based comparisons paste through the actual scalar-extension compositor. -/
theorem scalarIso_comp {R S T : CommAlgCat.{0} ℤ} (f : R ⟶ S) (g : S ⟶ T) :
    (scalarIso (f ≫ g)).hom ≫ (moduleFamily.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (regular R) =
      (scalarIso g).hom ≫ (moduleFamily.map g.toLoc).toFunctor.map (scalarIso f).hom := by
  apply conjugate_comp _ (basisIso R) (basisIso S) (basisIso T)
    (coefficientRealizationComparison moduleFamily (ModuleCat.of ℤ ℤ) f)
    (coefficientRealizationComparison moduleFamily (ModuleCat.of ℤ ℤ) g)
    (coefficientRealizationComparison moduleFamily (ModuleCat.of ℤ ℤ) (f ≫ g))
  have h := (coefficientRealizationPoint moduleFamily (ModuleCat.of ℤ ℤ)).composition f g ⟨PUnit.unit⟩
  exact h.trans (Category.id_comp _)

end SHIGURE.ConstrainedChanges.PrimitiveModuleCoefficients
