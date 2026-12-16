import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsData

/-! # Tensor Laws after the first descent in Theorem 10.6

## Implementation notes

Use the given identification of the first reconstruction with the double
family to transport both the tensor equations and the inclusions of
specified submodules. The inverse equivalence for each order puts the
tests back on the original cells of Definition 10.4.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorSupport TensorBridge WholeContext.Presentation
attribute [local instance] TensorAxis.flat_member
universe u v w
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)
  {k : Type u} [CommRing k] {J : Type w} (c : S ⟶ Spec (CommRingCat.of k))
  (L : J → Written k P) (X : (localLaws C K c L).FullSubcategory)

/-- In the coefficient-first step of Theorem 10.6, flat detection on the
cover of Setting 10.1(1) recovers every Law supported on the given piece. -/
theorem coeff_intermediate (Y : (coeffStage C K).test.FullSubcategory)
    (e : (coeffStage C K).refineCharts.obj Y ≅
      ((grid C K).first (horizontal C K) (vertical C K)).functor.obj X.obj)
    (i : K.Index) : satisfies c L (K.piece i) (Y.obj.obj i) := by
  let F := ((grid C K).first (horizontal C K) (vertical C K)).inverse
  let g := F.mapIso e ≪≫
    ((grid C K).first (horizontal C K) (vertical C K)).unitIso.symm.app X.obj
  exact (satisfies_iff_fppf (U := K.piece i) C c L (Y.obj.obj i)).mpr
    (local_transport C K c L g.symm X.property i)

/-- In the declaration-first step of Theorem 10.6, the joint support
condition of Setting 10.1 puts all references of each Law on one piece.
This detects the full family of Laws over each coefficient chart. -/
theorem decl_intermediate (joint : SupportCover.Together K (fun j => (L j).refs))
    (Y : (declStage C K).test.FullSubcategory)
    (e : (declStage C K).refineCharts.obj Y ≅
      ((grid C K).second (horizontal C K) (vertical C K)).functor.obj X.obj)
    (a : C.I₀) : satisfies (C.f a ≫ c) L U (Y.obj.obj a) := by
  let F := ((grid C K).second (horizontal C K) (vertical C K)).inverse
  let g := F.mapIso e ≪≫
    ((grid C K).second (horizontal C K) (vertical C K)).unitIso.symm.app X.obj
  exact (satisfies_iff_pieces (C.f a ≫ c) L K joint (Y.obj.obj a)).mpr
    (fun i => local_transport C K c L g.symm X.property i a)

end SHIGURE.TensorGrid
