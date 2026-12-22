import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelPullbacks
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelEvaluation

/-! # Original model values after arbitrary change of coefficients

## Implementation notes

Evaluation of the pullback in Part 3 is compared on an arbitrary test by
the Part 3 model isomorphism. Applying the reading and assembly comparisons
gives the square on affine graph tables. For an algebra tower its triangle
of spectra identifies the composite test with the original algebra,
without a flatness condition on either of the two ring maps.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
  {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Naturality on an individual module point before specialising the model arrows. -/
private theorem testComp_map {X Y Z : Scheme.{u}} {E F : X.Modules} (k : E ⟶ F)
    (f : Y ⟶ X) (q : Z ⟶ Y) (x : ModulePoint ((Scheme.Modules.pullback f).obj E) q) :
    (x ≫ (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map k)) ≫
        (Scheme.Modules.pullbackComp q f).hom.app F =
      (x ≫ (Scheme.Modules.pullbackComp q f).hom.app E) ≫
        (Scheme.Modules.pullback (q ≫ f)).map k := by
  simpa only [Category.assoc] using congrArg (fun h => x ≫ h)
    ((Scheme.Modules.pullbackComp q f).hom.naturality k)

/-- The actual Part 3 composition isomorphism on models is natural for all linear arrows. -/
def nativeTestComp {X Y Z : Scheme.{u}} (f : Y ⟶ X) (q : Z ⟶ Y) :
    LocallyFreePolynomialModels.pullbackFunctor (T := T) f ⋙
      LocallyFreePolynomialModels.evaluate Z q ≅
      LocallyFreePolynomialModels.evaluate Z (q ≫ f) :=
  NatIso.ofComponents (fun A => A.pullbackTestModelIso f Z q) (by
    intro A B H
    apply Model.hom_ext
    intro s x
    exact testComp_map (H.onSort s) f q x)

/-- The same comparison at a specified target of the test triangle.
Equality elimination is performed on arbitrary scheme tests before
any rings, tensor carriers or presentations are supplied. -/
def nativeTestOver {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {q : Z ⟶ X} (w : g ≫ f = q) :
    LocallyFreePolynomialModels.pullbackFunctor (T := T) f ⋙
      LocallyFreePolynomialModels.evaluate Z g ≅
      LocallyFreePolynomialModels.evaluate Z q := by
  subst q
  exact nativeTestComp f g

/-- On the composite itself the triangle has the original Part 3 action. -/
theorem nativeTestOver_apply {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : LocallyFreePolynomialModels X T) :
    (nativeTestOver f g rfl).hom.app A = (A.pullbackTestModelIso f Z g).hom := rfl

/-- Paste the local, assembly and Part 1 evaluation comparisons at the functor level. -/
private def evaluatedPullback {C D E L M : Type*}
    [Category C] [Category D] [Category E] [Category L] [Category M]
    {a : L ⥤ C} {b : M ⥤ D} {f : C ⥤ D} {g : L ⥤ M}
    {x : M ⥤ E} {u : C ⥤ E} {v : D ⥤ E}
    (e : g ⋙ b ≅ a ⋙ f) (q : x ≅ b ⋙ v) (p : f ⋙ v ≅ u) :
    g ⋙ x ≅ a ⋙ u :=
  Functor.isoWhiskerLeft g q ≪≫ Functor.isoWhiskerRight e v ≪≫ Functor.isoWhiskerLeft a p

/-- Compute the four component maps of a comparison before specializing to tests. -/
private theorem evaluatedPullback_app {C D E L M : Type*}
    [Category C] [Category D] [Category E] [Category L] [Category M]
    {a : L ⥤ C} {b : M ⥤ D} {f : C ⥤ D} {g : L ⥤ M}
    {x : M ⥤ E} {u : C ⥤ E} {v : D ⥤ E} {y : L ⥤ E}
    (e : g ⋙ b ≅ a ⋙ f) (q : x ≅ b ⋙ v) (p : f ⋙ v ≅ u) (r : y ≅ a ⋙ u) (A : L) :
    (evaluatedPullback e q p ≪≫ r.symm).hom.app A =
      (q.hom.app (g.obj A) ≫ v.map (e.hom.app A) ≫ p.hom.app (a.obj A)) ≫ r.inv.app A :=
  rfl

/-- Evaluate the coefficient-changed table on the given test algebra of the new base.
The resulting functor uses exactly the Part 1 evaluation on the composite scheme test. -/
def pullbackEvaluate (f : Spec (.of S) ⟶ Spec (.of R)) (U : Type u) [CommRing U]
    [Algebra S U] :
    pullback T f ⋙ testFunctor (R := S) U T ≅
      assembly R T ⋙ LocallyFreePolynomialModels.evaluate _ (affine S U ≫ f) :=
  evaluatedPullback (transferAssembly (LocallyFreePolynomialModels.pullbackFunctor f))
    (testFunctorIso (R := S) U T) (nativeTestComp f (affine S U))

variable [Algebra R S] [Algebra S U] [Algebra R U] [IsScalarTower R S U]

/-- The structure map of the composite algebra is the composite of the two spectrum maps. -/
theorem affine_tower :
    affine S U ≫ affine R S = affine R U :=
  (affineMap (IsScalarTower.toAlgHom R S U)).w

/-- Theorem 22.2a(3). Arbitrary scalar change followed by an arbitrary algebra test
recovers the whole original test model, naturally in every table and every comparison. -/
def pullbackTestIso (R S U : Type u) [CommRing R] [CommRing S] [CommRing U]
    [Algebra R S] [Algebra S U] [Algebra R U] [IsScalarTower R S U]
    (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    pullback T (affine R S) ⋙ testFunctor (R := S) U T ≅ testFunctor (R := R) U T :=
  evaluatedPullback
      (transferAssembly (LocallyFreePolynomialModels.pullbackFunctor (affine R S)))
      (testFunctorIso (R := S) U T)
      (nativeTestOver (affine R S) (affine S U) (affine_tower (R := R) (S := S) (U := U))) ≪≫
    (testFunctorIso (R := R) U T).symm

/-- The change comparison first evaluates the new table, applies the sheaf
comparison at this test and returns to the original tensor carriers. -/
theorem pullbackTestIso_app (A : ModelTable R T) :
    (pullbackTestIso R S U T).hom.app A =
      ((testFunctorIso (R := S) U T).hom.app ((pullback T (affine R S)).obj A) ≫
        (LocallyFreePolynomialModels.evaluate (T := T) _ (affine S U)).map
          ((transferAssembly (LocallyFreePolynomialModels.pullbackFunctor (affine R S))).hom.app A) ≫
        (nativeTestOver (T := T) (affine R S) (affine S U)
          (affine_tower (R := R) (S := S) (U := U))).hom.app ((assembly R T).obj A)) ≫
      (testFunctorIso (R := R) U T).inv.app A :=
  evaluatedPullback_app
    (transferAssembly (LocallyFreePolynomialModels.pullbackFunctor (affine R S)))
    (testFunctorIso (R := S) U T)
    (nativeTestOver (T := T) (affine R S) (affine S U)
      (affine_tower (R := R) (S := S) (U := U))) (testFunctorIso (R := R) U T) A

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
