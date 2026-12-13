import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheaf

/-! # Semilinear transport of Chapter 6 term values on test schemes -/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {k : Type u} [CommRing k] {X T T' : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The section map of the pullback unit is semilinear for the actual map on scalars. -/
private def testUnit (h : T' ⟶ T) (M : T.Modules) :
    M.val.obj (op ⊤) →ₛₗ[h.appTop.hom] ((Scheme.Modules.pullback h).obj M).val.obj (op ⊤) where
  toFun v := ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app M).val.app (op ⊤) v
  map_add' x y :=
    (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app M).val.app (op ⊤)).hom.map_add x y
  map_smul' r v :=
    (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app M).val.app (op ⊤)).hom.map_smul r v

/-- On sections this is the actual pullback of points, including the composition comparison. -/
def testSectionMap (g : T ⟶ X) (h : T' ⟶ T) (M : X.Modules) :
    ((Scheme.Modules.pullback g).obj M).val.obj (op ⊤) →ₛₗ[h.appTop.hom]
      ((Scheme.Modules.pullback (h ≫ g)).obj M).val.obj (op ⊤) :=
  (((Scheme.Modules.pullbackComp h g).hom.app M).val.app (op ⊤)).hom.comp
    (testUnit h ((Scheme.Modules.pullback g).obj M))

/-- The original point pullback has precisely the semilinear section map just constructed. -/
theorem testSectionMap_apply (g : T ⟶ X) (h : T' ⟶ T) (M : X.Modules) (x : ModulePoint M g) :
    modulePointTopEquiv M (h ≫ g) (modulePointPullback g h M x) =
      testSectionMap g h M (modulePointTopEquiv M g x) :=
  modulePointPullback_top g h M x

/-- On the canonical test triangle, the point pullback is the original pullback along the given map. -/
theorem modulePointPullbackOver_homMk (g : T ⟶ X) (h : T' ⟶ T) (M : X.Modules)
    (x : ModulePoint M g) :
    modulePointPullbackOver (Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g) M x =
      modulePointPullback g h M x := by
  simp only [modulePointPullbackOver, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app]
  rfl

namespace SheafPolynomialStructure

variable (A : SheafPolynomialStructure X sig) (c : k →+* Γ(X, ⊤))
  {Δ : List sig.SortType} {s : sig.SortType}

/-- The arithmetic of Definition 6.1 is preserved by actual test pullback. -/
theorem arithmetic_test (g : T ⟶ X) (h : T' ⟶ T) (p : PolynomialTerm k sig Δ s)
    (x : Assignment (fun t => ModulePoint (A.carrier t) g) Δ) :
    modulePointPullback g h (A.carrier s) ((A.arithmetic c g).value x p) =
      (A.arithmetic c (h ≫ g)).value
        (x.map (fun t => modulePointPullback g h (A.carrier t))) p := by
  refine CarrierArithmetic.value_map _ _ (A.testStructureMap g h) ?_ ?_ ?_ x p
  · intro t
    apply (modulePointTopEquiv (A.carrier t) (h ≫ g)).injective
    rw [testStructureMap_onSort, testSectionMap_apply, arithmetic_zero, arithmetic_zero, map_zero]
  · intro t a b
    apply (modulePointTopEquiv (A.carrier t) (h ≫ g)).injective
    simp only [testStructureMap_onSort, testSectionMap_apply, arithmetic_add, map_add]
  · intro t r a
    apply (modulePointTopEquiv (A.carrier t) (h ≫ g)).injective
    simp only [testStructureMap_onSort, testSectionMap_apply, arithmetic_scale, map_smulₛₗ]
    rfl

/-- Naturality also retains the comparison belonging to a specified test triangle. -/
theorem arithmetic_test_over {g : T ⟶ X} {g' : T' ⟶ X} (a : Over.mk g' ⟶ Over.mk g)
    (p : PolynomialTerm k sig Δ s) (x : Assignment (fun t => ModulePoint (A.carrier t) g) Δ) :
    modulePointPullbackOver a (A.carrier s) ((A.arithmetic c g).value x p) =
      (A.arithmetic c g').value (x.map (fun t => modulePointPullbackOver a (A.carrier t))) p := by
  obtain ⟨h, hh, rfl⟩ := Over.homMk_surjective a
  change T' ⟶ T at h
  change h ≫ g = g' at hh
  subst g'
  simpa only [modulePointPullbackOver_homMk] using A.arithmetic_test c g h p x

end SheafPolynomialStructure
end SHIGURE.PolynomialRealizations
