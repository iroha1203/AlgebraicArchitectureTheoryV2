import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelPullbacks
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveAffineSections
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphExtension

/-! # The actual tensor carrier after scalar extension

## Implementation notes

On the original spectrum map, full faithfulness of tilde identifies
each carrier of the changed table with its actual tensor product.
The comparison is natural in arbitrary linear model comparisons.
The tensor presentation from primitive module graphs is retained by
using the same canonical linear equivalence on each carrier.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (S : Type u) [CommRing S] [Algebra R S] {A B : ModelTable R T}

/-- Comparison of a scalar-changed assembled carrier with the pullback of its original sheaf. -/
def pulledCarrier (A : ModelTable R T) (s : T.signature.SortType) :
    sheaf (((pullback T (affine R S)).obj A).data.carrier s) ≅
      (Scheme.Modules.pullback (affine R S)).obj (sheaf (A.data.carrier s)) :=
  (LocallyFreePolynomialModels.carrier s).mapIso
    ((transferAssembly (LocallyFreePolynomialModels.pullbackFunctor (affine R S))).app A)

/-- On every original carrier the recovered local module after coefficient change
is naturally isomorphic to the actual tensor product. -/
def tensorIso (A : ModelTable R T) (s : T.signature.SortType) :
    ((pullback T (affine R S)).obj A).data.carrier s ≅ tensorCarrier S (A.data.carrier s) :=
  (tilde.fullyFaithfulFunctor (R := .of S)).preimageIso
    (pulledCarrier S A s ≪≫ affineIso S (A.data.carrier s))

/-- The same comparison with the presentation using only the primitive module relations. -/
def presentedIso (A : ModelTable R T) (s : T.signature.SortType) :
    ((pullback T (affine R S)).obj A).data.carrier s ≅
      ModuleCat.of S (PresentedExtension.Presented R S (A.data.carrier s)) :=
  tensorIso S A s ≪≫ (PresentedExtension.tensorEquiv R S (A.data.carrier s)).symm.toModuleIso

/-- The original sheaf map underlying the local tensor comparison. -/
theorem tensorIso_hom (A : ModelTable R T) (s : T.signature.SortType) :
    (tilde.functor (.of S)).map (tensorIso S A s).hom =
      (pulledCarrier S A s).hom ≫ (affineIso S (A.data.carrier s)).hom :=
  by
    rw [tensorIso, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.map_preimage, Iso.trans_hom]

/-- A natural transformation of sheaf models commutes on its underlying carrier maps. -/
private theorem carrier_naturality {C : Type*} [Category C]
    {X : Scheme.{u}} {F G : C ⥤ LocallyFreePolynomialModels X T}
    (e : F ≅ G) {P Q : C} (H : P ⟶ Q) (s : T.signature.SortType) :
    (F.map H).onSort s ≫ (e.hom.app Q).onSort s =
      (e.hom.app P).onSort s ≫ (G.map H).onSort s :=
  congrArg (fun k => k.onSort s) (e.hom.naturality H)

/-- Carrier identifications are natural in every original comparison, without bijectivity. -/
theorem pulledCarrier_natural (H : A ⟶ B) (s : T.signature.SortType) :
    (tilde.functor (.of S)).map ((Hom.maps ((pullback T (affine R S)).map H)).linear s) ≫
        (pulledCarrier S B s).hom =
      (pulledCarrier S A s).hom ≫ (Scheme.Modules.pullback (affine R S)).map
        ((tilde.functor (.of R)).map ((Hom.maps H).linear s)) :=
  carrier_naturality (transferAssembly (LocallyFreePolynomialModels.pullbackFunctor (affine R S))) H s

/-- Paste the carrier and tensor squares before specializing to the chosen presentations. -/
private theorem paste {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (h : F.FullyFaithful) {P Q U V : C} {M N : D}
    {a : P ⟶ Q} {b : M ⟶ N} {c : U ⟶ V}
    {i : F.obj P ⟶ M} {j : F.obj Q ⟶ N} {k : M ⟶ F.obj U} {l : N ⟶ F.obj V}
    {r : P ⟶ U} {s : Q ⟶ V}
    (left : F.map a ≫ j = i ≫ b) (right : b ≫ l = k ≫ F.map c)
    (top : F.map r = i ≫ k) (bottom : F.map s = j ≫ l) :
    a ≫ s = r ≫ c := by
  apply h.map_injective
  rw [Functor.map_comp, Functor.map_comp, top, bottom, ← Category.assoc, left,
    Category.assoc, right, Category.assoc]

/-- Theorem 22.2a(3). Every coefficient-changed linear graph acts by scalar extension
on the recovered tensor modules, naturally in all the local arrows. -/
theorem tensorIso_natural (H : A ⟶ B) (s : T.signature.SortType) :
    (Hom.maps ((pullback T (affine R S)).map H)).linear s ≫ (tensorIso S B s).hom =
      (tensorIso S A s).hom ≫
        ModuleCat.ofHom (X := tensorCarrier S (A.data.carrier s))
          (Y := tensorCarrier S (B.data.carrier s)) (((Hom.maps H).linear s).hom.baseChange S) :=
  paste (tilde.fullyFaithfulFunctor (R := .of S)) (pulledCarrier_natural S H s)
    (affineIso_map S ((Hom.maps H).linear s)) (tensorIso_hom S A s) (tensorIso_hom S B s)

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
