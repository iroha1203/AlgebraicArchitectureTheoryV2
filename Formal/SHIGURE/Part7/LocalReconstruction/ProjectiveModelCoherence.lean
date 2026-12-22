import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelPullbacks

/-! # Unit and composition squares for the affine reading functor

## Implementation notes

For a comparison between semantic changes the square is the image of
naturality at the presentation counit. For successive changes apply
the same argument to the intermediate presentation. These formulas
compare both paths in the actual reading category, including the
semantic unit and composition maps for pullback of sheaves.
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

/-- The presentation comparison on a read object is the reading of the semantic comparison. -/
theorem transferId_read (A : SchemeModels R T) :
    (transferId R T).hom.app ((reading R T).obj A) =
      (readingTransfer (𝟭 (SchemeModels R T))).hom.app A :=
  readingSquare_id (fullyFaithful R T) (assemblyReading R T) (readingAssembly R T)
    transferId_map A

/-- The reading square for any actual comparison between changes. -/
theorem transferIso_read {F G : SchemeModels R T ⥤ SchemeModels S V} (e : F ≅ G)
    (A : SchemeModels R T) :
    (transferIso e).hom.app ((reading R T).obj A) ≫ (readingTransfer G).hom.app A =
      (readingTransfer F).hom.app A ≫ (reading S V).map (e.hom.app A) :=
  readingSquare_change (readingAssembly R T) e (reading S V) A

/-- The composition square for any successive changes of rings or theories. -/
theorem transferComp_read (F : SchemeModels R T ⥤ SchemeModels S V) (G : SchemeModels S V ⥤ SchemeModels U W)
    (A : SchemeModels R T) :
    (transferComp F G).hom.app ((reading R T).obj A) ≫ (readingTransfer (F ⋙ G)).hom.app A =
      (transfer G).map ((readingTransfer F).hom.app A) ≫ (readingTransfer G).hom.app (F.obj A) :=
  readingSquare_comp (readingAssembly R T) F G (readingAssembly S V) (reading U W) A

/-- Read a comparison of a composite independently of its concrete formula. -/
theorem transferCompIso_read (F : SchemeModels R T ⥤ SchemeModels S V) (G : SchemeModels S V ⥤ SchemeModels U W)
    {K : SchemeModels R T ⥤ SchemeModels U W} (e : F ⋙ G ≅ K) (A : SchemeModels R T) :
    (transferComp F G ≪≫ transferIso e).hom.app ((reading R T).obj A) ≫
        (readingTransfer K).hom.app A =
      (transfer G).map ((readingTransfer F).hom.app A) ≫
        (readingTransfer G).hom.app (F.obj A) ≫ (reading U W).map (e.hom.app A) := by
  rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc, transferIso_read,
    ← Category.assoc, transferComp_read, Category.assoc]

/-- Reading the Part 3 unit retains the same presentation isomorphism. -/
theorem transferUnitIso_read {F : SchemeModels R T ⥤ SchemeModels R T} (e : F ≅ 𝟭 _) (A : SchemeModels R T) :
    (transferIso e ≪≫ transferId R T).hom.app ((reading R T).obj A) =
      (readingTransfer F).hom.app A ≫ (reading R T).map (e.hom.app A) := by
  rw [Iso.trans_hom, NatTrans.comp_app, transferId_read]
  exact transferIso_read e A

/-- Reading the Part 3 coefficient unit gives the unit on the local tables. -/
theorem pullbackId_read (A : SchemeModels R T) :
    (pullbackId R T).hom.app ((reading R T).obj A) =
      (readingTransfer (LocallyFreePolynomialModels.pullbackFunctor
        (𝟙 (Spec (.of R))))).hom.app A ≫ (reading R T).map A.pullbackIdIso.hom :=
  transferUnitIso_read (LocallyFreePolynomialModels.pullbackId _) A

/-- Theorem 22.2a(3). The local and semantic composition comparisons agree
under reading for every pair of affine coefficient changes. -/
theorem pullbackComp_read (f : Spec (.of S) ⟶ Spec (.of R)) (g : Spec (.of U) ⟶ Spec (.of S))
    (A : SchemeModels R T) :
    let F := LocallyFreePolynomialModels.pullbackFunctor (T := T) f
    let G := LocallyFreePolynomialModels.pullbackFunctor (T := T) g
    (pullbackComp T f g).hom.app ((reading R T).obj A) ≫
        (readingTransfer (LocallyFreePolynomialModels.pullbackFunctor (g ≫ f))).hom.app A =
      (transfer G).map ((readingTransfer F).hom.app A) ≫
        (readingTransfer G).hom.app (F.obj A) ≫ (reading U T).map (A.pullbackCompIso f g).hom :=
  transferCompIso_read (LocallyFreePolynomialModels.pullbackFunctor f)
    (LocallyFreePolynomialModels.pullbackFunctor g) (LocallyFreePolynomialModels.pullbackComp f g) A

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
