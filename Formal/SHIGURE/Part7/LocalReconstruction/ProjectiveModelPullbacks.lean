import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelCategory
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTransport

/-! # Arbitrary coefficient changes on affine locally free model tables

## Implementation notes

Conjugate a change of semantic categories by the two explicit reconstruction functors.
The intermediate isomorphisms are retained in the comparison with
composite changes. The unit and composition squares use the original
coefficient comparisons on all sheaf models and their arrows.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
  {T V W : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
  [IsEmpty W.signature.Rel] [IsEmpty W.signature.Partial]

open Transport

/-- The actual ambient affine model category on the spectrum of the given ring. -/
abbrev SchemeModels (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :=
  LocallyFreePolynomialModels (Spec (.of R)) T

/-- Transfer any allowed change of coefficient ring or theory to the local tables. -/
def transfer (F : SchemeModels R T ⥤ SchemeModels S V) : ModelTable R T ⥤ ModelTable S V :=
  assembly R T ⋙ F ⋙ reading S V

/-- Every transfer commutes with assembly by the explicit chosen presentation isomorphisms. -/
def transferAssembly (F : SchemeModels R T ⥤ SchemeModels S V) :
    transfer F ⋙ assembly S V ≅ assembly R T ⋙ F :=
  assemblySquare (assembly R T) F (readingAssembly S V)

/-- The dual square for reading recovers the complete semantic change. -/
def readingTransfer (F : SchemeModels R T ⥤ SchemeModels S V) :
    reading R T ⋙ transfer F ≅ F ⋙ reading S V :=
  readingSquare (readingAssembly R T) F (reading S V)

/-- Transfer a comparison of changes on every local arrow. -/
def transferIso {F G : SchemeModels R T ⥤ SchemeModels S V} (e : F ≅ G) : transfer F ≅ transfer G :=
  changeSquare (assembly R T) e (reading S V)

/-- Transfer a composite using the actual presentation comparison in the middle. -/
def transferComp (F : SchemeModels R T ⥤ SchemeModels S V) (G : SchemeModels S V ⥤ SchemeModels U W) :
    transfer F ⋙ transfer G ≅ transfer (F ⋙ G) :=
  compositionSquare (assembly R T) F G (readingAssembly S V) (reading U W)

/-- Assembling a transferred comparison returns precisely the original comparison. -/
theorem transferIso_map {F G : SchemeModels R T ⥤ SchemeModels S V} (e : F ≅ G) (A : ModelTable R T) :
    (assembly S V).map ((transferIso e).hom.app A) ≫ (transferAssembly G).hom.app A =
      (transferAssembly F).hom.app A ≫ e.hom.app A.assemble :=
  assemblySquare_change (assembly R T) e (readingAssembly S V) A

/-- The middle comparison in a composite is exactly the one used in assembly into sheaf models. -/
theorem transferComp_map (F : SchemeModels R T ⥤ SchemeModels S V) (G : SchemeModels S V ⥤ SchemeModels U W)
    (A : ModelTable R T) :
    (assembly U W).map ((transferComp F G).hom.app A) ≫ (transferAssembly (F ⋙ G)).hom.app A =
      (transferAssembly G).hom.app ((transfer F).obj A) ≫ G.map ((transferAssembly F).hom.app A) :=
  assemblySquare_comp (assembly R T) F G (readingAssembly S V) (readingAssembly U W) A

/-- The identity change on local objects uses the original assembly-reading comparison. -/
def transferId (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    transfer (𝟭 (SchemeModels R T)) ≅ 𝟭 _ :=
  insertIdentity (assemblyReading R T)

/-- Assembly sends the transferred unit to the original presentation comparison. -/
theorem transferId_map (A : ModelTable R T) :
    (assembly R T).map ((transferId R T).hom.app A) =
      (transferAssembly (𝟭 (SchemeModels R T))).hom.app A :=
  assemblySquare_id (fullyFaithful R T) (readingAssembly R T) A

/-- Pullback along any map of affine schemes, including nonflat coefficient changes. -/
def pullback (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (f : Spec (.of S) ⟶ Spec (.of R)) : ModelTable R T ⥤ ModelTable S T :=
  transfer (LocallyFreePolynomialModels.pullbackFunctor f)

/-- The unit comparison on local tables retains the actual module pullback unit. -/
def pullbackId (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    pullback T (𝟙 (Spec (.of R))) ≅ 𝟭 (ModelTable R T) :=
  transferIso (LocallyFreePolynomialModels.pullbackId _) ≪≫ transferId R T

/-- Composition of arbitrary affine changes includes the module compositor of Part 3. -/
def pullbackComp (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (f : Spec (.of S) ⟶ Spec (.of R)) (g : Spec (.of U) ⟶ Spec (.of S)) :
    pullback T f ⋙ pullback T g ≅ pullback T (g ≫ f) :=
  transferComp (LocallyFreePolynomialModels.pullbackFunctor f)
    (LocallyFreePolynomialModels.pullbackFunctor g) ≪≫
      transferIso (LocallyFreePolynomialModels.pullbackComp f g)

/-- Assemble the composite before substituting any particular semantic comparison. -/
theorem transferCompIso_map (F : SchemeModels R T ⥤ SchemeModels S V) (G : SchemeModels S V ⥤ SchemeModels U W)
    {K : SchemeModels R T ⥤ SchemeModels U W} (e : F ⋙ G ≅ K) (A : ModelTable R T) :
    (assembly U W).map ((transferComp F G ≪≫ transferIso e).hom.app A) ≫
        (transferAssembly K).hom.app A =
      (transferAssembly G).hom.app ((transfer F).obj A) ≫
        G.map ((transferAssembly F).hom.app A) ≫ e.hom.app A.assemble := by
  rw [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    transferIso_map, ← Category.assoc, transferComp_map, Category.assoc]

/-- Assemble a chosen unit comparison through the chosen affine presentations. -/
theorem transferUnitIso_map {F : SchemeModels R T ⥤ SchemeModels R T} (e : F ≅ 𝟭 _) (A : ModelTable R T) :
    (assembly R T).map ((transferIso e ≪≫ transferId R T).hom.app A) =
      (transferAssembly F).hom.app A ≫ e.hom.app A.assemble := by
  rw [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, transferId_map]
  exact transferIso_map e A

/-- The local unit has exactly the specified semantic component under the assembly square. -/
theorem pullbackId_map (A : ModelTable R T) :
    (assembly R T).map ((pullbackId R T).hom.app A) =
      (transferAssembly (LocallyFreePolynomialModels.pullbackFunctor
        (𝟙 (Spec (.of R))))).hom.app A ≫ A.assemble.pullbackIdIso.hom :=
  transferUnitIso_map (LocallyFreePolynomialModels.pullbackId _) A

/-- Assembly recovers the whole composition square for the actual affine pullback maps. -/
theorem pullbackComp_map (f : Spec (.of S) ⟶ Spec (.of R)) (g : Spec (.of U) ⟶ Spec (.of S))
    (A : ModelTable R T) :
    let F := LocallyFreePolynomialModels.pullbackFunctor (T := T) f
    let G := LocallyFreePolynomialModels.pullbackFunctor (T := T) g
    (assembly U T).map ((pullbackComp T f g).hom.app A) ≫
        (transferAssembly (LocallyFreePolynomialModels.pullbackFunctor (g ≫ f))).hom.app A =
      (transferAssembly G).hom.app ((transfer F).obj A) ≫
        G.map ((transferAssembly F).hom.app A) ≫ (A.assemble.pullbackCompIso f g).hom :=
  transferCompIso_map (LocallyFreePolynomialModels.pullbackFunctor f)
    (LocallyFreePolynomialModels.pullbackFunctor g) (LocallyFreePolynomialModels.pullbackComp f g) A

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
