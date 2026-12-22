import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelEvaluation
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModuleTables

/-! # Change of algebra tests on the affine graph category

## Implementation notes

A test change sends every input tensor to its actual scalar extension.
Naturality of each primitive supplies a map of the original Law models.
Each linear comparison commutes with this map. The resulting functor
in both variables agrees with the spectrum comparison on all points.
We identify its exact image on arrows through the linear graph equivalence.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U] [Algebra R S] [Algebra R U]
  {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {A B : ModelTable R T}

/-- Every algebra homomorphism acts on the whole model on the original tensor points. -/
def changeTest (A : ModelTable R T) (f : S →ₐ[R] U) : A.evaluate S ⟶ A.evaluate U :=
  ObjectProperty.homMk
    { onSort := fun s => push (A.data.carrier s) f
      total_comm := fun a => (A.data.total a).natural f
      quantity_comm := fun q => (A.data.quantity q).natural f
      relation_mem := fun r => isEmptyElim r
      partial_mem := fun p => isEmptyElim p
      partial_comm := fun p => isEmptyElim p }

/-- The map of models uses the given algebra map on the scalar factor in every sort. -/
theorem changeTest_apply (A : ModelTable R T) (f : S →ₐ[R] U) (s) (x) :
    (A.changeTest f).hom.onSort s x = push (A.data.carrier s) f x := rfl

/-- Under the spectrum comparison, this is pullback along precisely the relative
morphism of affine tests associated to the given algebra map. -/
theorem spectrumIso_change (A : ModelTable R T) (f : S →ₐ[R] U) (s) (x) :
    (A.spectrumIso U).hom.hom.onSort s ((A.changeTest f).hom.onSort s x) =
      modulePointPullbackOver (affineMap f) (sheaf (A.data.carrier s))
        ((A.spectrumIso S).hom.hom.onSort s x) :=
  (spectrumPoints_natural (M := A.data.carrier s) f x).symm

/-- Test changes commute with every model comparison, including maps of different ranks. -/
theorem changeTest_natural (H : A ⟶ B) (f : S →ₐ[R] U) :
    testHom S H ≫ B.changeTest f = A.changeTest f ≫ testHom U H := by
  apply Model.hom_ext
  intro s x
  exact push_map f ((Hom.maps H).linear s) x

/-- Direct evaluation of the local object is functorial on the entire algebra category. -/
def tests (A : ModelTable R T) : CommAlgCat.{u} R ⥤ Model T where
  obj S := A.evaluate S
  map f := A.changeTest f.hom
  map_id S := by
    apply Model.hom_ext
    intro s x
    exact push_id (M := A.data.carrier s) x
  map_comp f g := by
    apply Model.hom_ext
    intro s x
    exact push_comp (M := A.data.carrier s) f.hom g.hom x

/-- All algebra changes are natural in the original model, with its existing test maps. -/
def allTests (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    ModelTable R T ⥤ (CommAlgCat.{u} R ⥤ Model T) where
  obj := tests
  map H :=
    { app := fun S => testHom S H
      naturality := fun _ _ f => (changeTest_natural H f.hom).symm }
  map_id A := by
    apply NatTrans.ext
    funext S
    exact (testFunctor (R := R) S T).map_id A
  map_comp H K := by
    apply NatTrans.ext
    funext S
    exact (testFunctor (R := R) S T).map_comp H K

/-- The original function on one actual tensor carrier of a natural transformation. -/
def testValue (η : A.tests ⟶ B.tests) (S : CommAlgCat.{u} R) (s) :
    S ⊗[R] A.data.carrier s → S ⊗[R] B.data.carrier s :=
  (η.app S).hom.onSort s

/-- Linear comparisons, with addition and all test scalars checked independently. -/
abbrev LinearTests (A B : ModelTable R T) :=
  {η : A.tests ⟶ B.tests // ∀ (S : CommAlgCat.{u} R) (s), IsLinearMap S (testValue η S s)}

/-- Recover the complete linear graph at a sort from a natural family of model maps. -/
def linearGraph (η : LinearTests A B) (s) :
    LinearGraph (A.data.carrier s) (B.data.carrier s) where
  graph := Graph.ofValues (fun S => testValue η.val S s) (by
    intro S U f x
    exact congrArg (fun H : A.evaluate S ⟶ B.evaluate U => H.hom.onSort s x)
      (η.val.naturality (CommAlgCat.ofHom f)).symm)
  add S x y := by
    simp only [Graph.app_ofValues]
    exact (η.property S s).map_add x y
  smul S c x := by
    simp only [Graph.app_ofValues]
    exact (η.property S s).map_smul c x

/-- The linear graph retains every original singleton of the family. -/
theorem linearGraph_apply (η : LinearTests A B) (S : CommAlgCat.{u} R) (s) (x) :
    (linearGraph η s).graph.app S x = (η.val.app S).hom.onSort s x :=
  MapTable.apply_read (fun U : CommAlgCat.{u} R => testValue η.val U s) S x

/-- All linear graph tables on the original modules supplied by a natural family. -/
def readMaps (η : LinearTests A B) : Components A B :=
  fun s => (linearTables (A.data.modules s) (B.data.modules s)).symm (linearGraph η s)

/-- Reading the linear comparisons from their scalar extensions preserves the entire map. -/
theorem readMaps_apply (η : LinearTests A B) (S : CommAlgCat.{u} R) :
    (readMaps η).app S = (η.val.app S).hom.onSort := by
  funext s x
  have e : LinearGraph.read ((readMaps η).linear s) = linearGraph η s :=
    (linearTables (A.data.modules s) (B.data.modules s)).apply_symm_apply _
  rw [← linearGraph_apply, ← e, LinearGraph.read_app]
  rfl

/-- Every natural linear comparison preserves the primitives of the original local object. -/
def readTests (η : LinearTests A B) : A ⟶ B where
  maps := readMaps η
  total_comm f S x := by
    rw [readMaps_apply]
    exact (η.val.app S).hom.total_comm f x
  quantity_comm q S x := by
    rw [readMaps_apply]
    exact (η.val.app S).hom.quantity_comm q x

/-- Every local arrow gives a natural comparison with precisely the required linearity. -/
def writeTests (H : A ⟶ B) : LinearTests A B :=
  ⟨(allTests R T).map H, fun S s =>
    ⟨(((Hom.maps H).linear s).hom.baseChange S).map_add,
      (((Hom.maps H).linear s).hom.baseChange S).map_smul⟩⟩

/-- Theorem 22.2a(3). The recovered arrows are exactly the natural comparisons
that preserve addition and scalar multiplication at every test and every sort. -/
def linearTestEquiv (A B : ModelTable R T) : (A ⟶ B) ≃ LinearTests A B where
  toFun := writeTests
  invFun := readTests
  left_inv H := by
    apply Hom.ext
    funext s
    apply (linearTables (A.data.modules s) (B.data.modules s)).injective
    change linearTables _ _ ((readMaps (writeTests H)) s) =
      LinearGraph.read ((Hom.maps H).linear s)
    rw [readMaps, Equiv.apply_symm_apply]
    apply LinearGraph.ext
    apply Graph.ext
    intro S x
    rw [linearGraph_apply, LinearGraph.read_app]
    rfl
  right_inv η := by
    apply Subtype.ext
    apply NatTrans.ext
    funext S
    apply Model.hom_ext
    intro s x
    exact congrFun (congrFun (readMaps_apply η S) s) x

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
