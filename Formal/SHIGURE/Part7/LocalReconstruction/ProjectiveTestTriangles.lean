import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelChange
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PointedCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTest
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback

/-! # Naturality of projective polynomial models in the algebra test

## Implementation notes

The isomorphism at a fixed scalar extension acts on all test models.
We compare it along an arbitrary morphism of test algebras. The two
triangles of spectra use the same scheme morphism. Pasting squares of
Part 1 model maps keeps the proof independent of the chosen module
presentations and avoids expanding any composite interpretation.
The component over a typed algebra tower is first stated with its
concrete endpoints. The version for the algebra category fixes the
scalar tower by composition. This keeps the kernel from comparing
large expressions for evaluated models when checking naturality.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

namespace Test

variable {X Y V W : Scheme.{u}}

/-- Restriction of an evaluated model along a triangle of scheme tests. -/
def along (A : LocallyFreePolynomialModels X T) {g : V ⟶ X} {g' : W ⟶ X}
    (k : W ⟶ V) (w : k ≫ g = g') : A.toModel V g ⟶ A.toModel W g' := by
  subst g'
  exact A.testModelHom g k

/-- The underlying map of the evaluated model uses the actual base triangle. -/
theorem along_apply (A : LocallyFreePolynomialModels X T) {g : V ⟶ X} {g' : W ⟶ X}
    (k : W ⟶ V) (w : k ≫ g = g') (s) (x) :
    (along A k w).hom.onSort s x =
      modulePointPullbackOver (Over.homMk k w : Over.mk g' ⟶ Over.mk g)
        (A.str.carrier s) x := by
  subst g'
  exact (modulePointPullbackOver_homMk g k (A.str.carrier s) x).symm

/-- The test map commutes with every comparison of the original models. -/
theorem along_natural {A B : LocallyFreePolynomialModels X T} (H : A ⟶ B)
    {g : V ⟶ X} {g' : W ⟶ X} (k : W ⟶ V) (w : k ≫ g = g') :
    along A k w ≫ H.toNativeModelHom W g' =
      H.toNativeModelHom V g ≫ along B k w := by
  apply Model.hom_ext
  intro s x
  change (H.toNativeModelHom W g').hom.onSort s ((along A k w).hom.onSort s x) =
    (along B k w).hom.onSort s ((H.toNativeModelHom V g).hom.onSort s x)
  rw [along_apply, along_apply]
  exact ((SheafNaturalMap.ofModuleHom (H.onSort s)).naturality_over
    (Over.homMk k w : Over.mk g' ⟶ Over.mk g) x).symm

/-- Comparing a pullback with the composite scheme test commutes with
the same test morphism in each slice. -/
theorem compare_natural (A : LocallyFreePolynomialModels X T) (f : Y ⟶ X)
    {g : V ⟶ Y} {g' : W ⟶ Y} {q : V ⟶ X} {q' : W ⟶ X}
    (p : g ≫ f = q) (p' : g' ≫ f = q') (k : W ⟶ V)
    (w : k ≫ g = g') (v : k ≫ q = q') :
    along (A.pullback f) k w ≫ (nativeTestOver f g' p').hom.app A =
      (nativeTestOver f g p).hom.app A ≫ along A k v := by
  subst q q' g'
  rw [nativeTestOver_apply, nativeTestOver_apply]
  apply Model.hom_ext
  intro s x
  change ((A.pullbackTestModelIso f W (k ≫ g)).hom.hom.onSort s
    ((along (A.pullback f) k rfl).hom.onSort s x)) =
    (along A k v).hom.onSort s ((A.pullbackTestModelIso f V g).hom.hom.onSort s x)
  rw [along_apply, along_apply, modulePointPullbackOver_homMk]
  exact (modulePointPullback_comp f g k (A.str.carrier s) x).symm

end Test

variable {R S U V : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing V]

/-- Direct algebra tests and the associated spectrum tests have the same
transition on every model, including models with nonconstant operations. -/
theorem spectrumIso_along [Algebra R U] [Algebra R V] (A : ModelTable R T) (k : U →ₐ[R] V) :
    A.changeTest k ≫ (A.spectrumIso V).hom =
      (A.spectrumIso U).hom ≫ Test.along A.assemble (affineMap k).left (affineMap k).w := by
  apply Model.hom_ext
  intro s x
  rw [Model.comp_apply, Model.comp_apply, Test.along_apply]
  have w : (Over.homMk (affineMap k).left (affineMap k).w :
      Over.mk (affine R V) ⟶ Over.mk (affine R U)) = affineMap k := by ext; rfl
  rw [w]
  exact (spectrumPoints_natural (M := A.data.carrier s) k x).symm

/-- Paste the two original evaluations, their comparison arrows and the
same test triangle. The final comparison is used in the inverse direction. -/
private theorem paste_tests {C : Type*} [Category C] {a b c d e x y z u v : C}
    {A : a ⟶ x} {B : b ⟶ y} {D : c ⟶ z} {E : d ⟶ u} {J : e ⟶ v}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {i : e ≅ d}
    {f' : x ⟶ y} {g' : y ⟶ z} {h' : z ⟶ u} {i' : v ≅ u}
    (s : A ≫ f' = f ≫ B) (t : B ≫ g' = g ≫ D) (r : D ≫ h' = h ≫ E)
    (q : J ≫ i'.hom = i.hom ≫ E) :
    A ≫ (f' ≫ g' ≫ h') ≫ i'.inv = ((f ≫ g ≫ h) ≫ i.inv) ≫ J := by
  have l : E ≫ i'.inv = i.inv ≫ J := by
    rw [Iso.comp_inv_eq, Category.assoc, q, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [← Category.assoc, s, Category.assoc, ← Category.assoc B, t, Category.assoc,
    ← Category.assoc D, r, Category.assoc, l]

variable [Algebra R S] [Algebra S U] [Algebra R U] [IsScalarTower R S U]
  [Algebra S V] [Algebra R V] [IsScalarTower R S V]

/-- Compare the actual evaluated objects on one scalar extension. -/
def testAt (S : Type u) [CommRing S] [Algebra R S] (A : ModelTable R T)
    (W : Type u) [CommRing W] [Algebra S W] [Algebra R W] [IsScalarTower R S W] :
    ((pullback T (affine R S)).obj A).evaluate W ≅ A.evaluate W :=
  (pullbackTestIso R S W T).app A

/-- Theorem 22.2a(3). On each relative test map the comparison for a
coefficient extension sends the new action to the original action along
the same map of rings. The algebra map need not be invertible. -/
theorem pullbackTestIso_natural (A : ModelTable R T) (k : U →ₐ[S] V) :
    ((pullback T (affine R S)).obj A).changeTest k ≫ (testAt S A V).hom =
      (testAt S A U).hom ≫ A.changeTest (k.restrictScalars R) := by
  simp only [testAt, Iso.app_hom, pullbackTestIso_app]
  exact paste_tests
    (spectrumIso_along ((pullback T (affine R S)).obj A) k)
    (Test.along_natural
      ((transferAssembly (LocallyFreePolynomialModels.pullbackFunctor (affine R S))).hom.app A)
      (affineMap k).left (affineMap k).w)
    (Test.compare_natural A.assemble (affine R S)
      (affine_tower (R := R) (S := S) (U := U)) (affine_tower (R := R) (S := S) (U := V))
      (affineMap k).left (affineMap k).w (affineMap (k.restrictScalars R)).w)
    (spectrumIso_along A (k.restrictScalars R))

open ConstrainedChanges

/-- A single component over an algebra of the new coefficient ring. -/
def testComponent (S : Type u) [CommRing S] [Algebra R S] (A : ModelTable R T)
    (W : CommAlgCat.{u} S) :
    ((pullback T (affine R S)).obj A).evaluate W ≅
      A.evaluate ((coefficientAlgebraRestriction (R := S) R).obj W) := by
  letI : Algebra R W := Algebra.compHom W (algebraMap R S)
  letI : IsScalarTower R S W := IsScalarTower.of_algebraMap_eq' rfl
  exact testAt S A W

/-- The naturality square on the restriction functor. -/
theorem testComponent_map (A : ModelTable R T) {W W' : CommAlgCat.{u} S} (k : W ⟶ W') :
    ((pullback T (affine R S)).obj A).changeTest k.hom ≫ (testComponent S A W').hom =
      (testComponent S A W).hom ≫
        A.changeTest ((coefficientAlgebraRestriction (R := S) R).map k).hom := by
  letI : Algebra R W := Algebra.compHom W (algebraMap R S)
  letI : IsScalarTower R S W := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra R W' := Algebra.compHom W' (algebraMap R S)
  letI : IsScalarTower R S W' := IsScalarTower.of_algebraMap_eq' rfl
  have e : ((coefficientAlgebraRestriction (R := S) R).map k).hom =
      k.hom.restrictScalars R := by
    apply AlgHom.ext
    intro x
    rfl
  have t := pullbackTestIso_natural (R := R) (S := S) (U := W) (V := W') A k.hom
  rw [e, testComponent, testComponent]
  exact t

/-- At a fixed test algebra, the comparison is natural in the table. -/
theorem testAt_table (S : Type u) [CommRing S] [Algebra R S]
    {A B : ModelTable R T} (H : A ⟶ B) (W : Type u) [CommRing W]
    [Algebra S W] [Algebra R W] [IsScalarTower R S W] :
    testHom W ((pullback T (affine R S)).map H) ≫ (testAt S B W).hom =
      (testAt S A W).hom ≫ testHom W H := by
  simp only [testAt, Iso.app_hom]
  exact (pullbackTestIso R S W T).hom.naturality H

/-- On a test in the new base, use the same underlying algebra in the
original base via the structure map. -/
theorem testComponent_table (S : Type u) [CommRing S] [Algebra R S]
    {A B : ModelTable R T} (H : A ⟶ B) (W : CommAlgCat.{u} S) :
    testHom W ((pullback T (affine R S)).map H) ≫ (testComponent S B W).hom =
      (testComponent S A W).hom ≫
        testHom ((coefficientAlgebraRestriction (R := S) R).obj W) H := by
  letI : Algebra R W := Algebra.compHom W (algebraMap R S)
  letI : IsScalarTower R S W := IsScalarTower.of_algebraMap_eq' rfl
  exact testAt_table S H W

/-- The full test functor of the changed table is the original test
functor precomposed with the ground-algebra restriction of Part 3. -/
def pullbackTestsIso (S : Type u) [CommRing S] [Algebra R S] (A : ModelTable R T) :
    ((pullback T (affine R S)).obj A).tests ≅
      coefficientAlgebraRestriction (R := S) R ⋙ A.tests :=
  NatIso.ofComponents (testComponent S A) (fun k => testComponent_map A k)

/-- Theorem 22.2a(3). Coefficient change commutes with the full two-variable
evaluation, natural in both the affine graph table and the test algebra. -/
def pullbackAllTestsIso (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    pullback T (affine R S) ⋙ allTests S T ≅
      allTests R T ⋙ (Functor.whiskeringLeft _ _ (Model T)).obj
        (ConstrainedChanges.coefficientAlgebraRestriction (R := S) R) :=
  NatIso.ofComponents (pullbackTestsIso S) (by
    intro A B H
    apply NatTrans.ext
    funext W
    exact testComponent_table S H W)

/-- On each table and algebra the two-variable comparison has the original
component constructed using the coefficient triangle. -/
theorem pullbackAllTestsIso_app (A : ModelTable R T) (W : CommAlgCat.{u} S) :
    ((pullbackAllTestsIso R S T).hom.app A).app W = (testComponent S A W).hom := by
  simp only [pullbackAllTestsIso, pullbackTestsIso, NatIso.ofComponents_hom_app]

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
