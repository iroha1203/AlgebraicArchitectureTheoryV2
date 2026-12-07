import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalData

/-! # Actual cocycle of the original GL descent datum -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal PolynomialCandidatePointOverlap

/-- Original forward GL products compose the actual framed carrier maps
in their original arrow order. -/
private theorem framedGL_product {Y : Scheme.{u}} {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (E F H : sig.SortType → Y.Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf Y (rank s) ≅ E s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf Y (rank s) ≅ F s)
    (c : ∀ s, RealizationFamilies.Marked.freeModuleSheaf Y (rank s) ≅ H s)
    (G K : PolynomialBasisFamily Γ(Y, ⊤) rank) (s : sig.SortType) :
    (a s).inv ≫ (polynomialBasisSheafAutomorphismMulEquiv Y rank (K * G) s).hom ≫ (c s).hom =
      ((a s).inv ≫ (polynomialBasisSheafAutomorphismMulEquiv Y rank G s).hom ≫ (b s).hom) ≫
        ((b s).inv ≫ (polynomialBasisSheafAutomorphismMulEquiv Y rank K s).hom ≫ (c s).hom) := by
  rw [polynomialBasisSheafAutomorphism_mul]
  simp only [Pi.mul_apply, Aut.Aut_mul_def, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- Fixed-theory model arrows with framed GL readouts satisfy the original
cocycle when their forward basis matrices do. The proof compares actual
carrier morphisms after the abstract models have been fixed. -/
private theorem framedGL_cocycle
    {V : Theory.{u}} [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds V.signature}
    {Y : Scheme.{u}} {A B C : SheafPolynomialModel Y V rank d}
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf Y (rank s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf Y (rank s) ≅ B.str.carrier s)
    (c : ∀ s, RealizationFamilies.Marked.freeModuleSheaf Y (rank s) ≅ C.str.carrier s)
    (G K J : PolynomialBasisFamily Γ(Y, ⊤) rank)
    (product : J = K * G)
    (f_read : ∀ s, f.onSort s = (a s).inv ≫
      (polynomialBasisSheafAutomorphismMulEquiv Y rank G s).hom ≫ (b s).hom)
    (g_read : ∀ s, g.onSort s = (b s).inv ≫
      (polynomialBasisSheafAutomorphismMulEquiv Y rank K s).hom ≫ (c s).hom)
    (h_read : ∀ s, h.onSort s = (a s).inv ≫
      (polynomialBasisSheafAutomorphismMulEquiv Y rank J s).hom ≫ (c s).hom) :
    f ≫ g = h := by
  subst J
  apply SheafPolynomialHom.ext
  funext s
  exact (sheafPolynomial_comp_onSort f g s).trans
    ((congrArg₂ (fun x y => x ≫ y) (f_read s) (g_read s)).trans
      ((framedGL_product rank A.str.carrier B.str.carrier C.str.carrier a b c G K s).symm.trans
        (h_read s).symm))

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left)

namespace RawPairwiseGL
variable {P T cover} (D : RawPairwiseGL P T cover)

/-- The original triple matrix equation gives the cocycle of the same
actual overlap maps, with all three original endpoint objects retained. -/
theorem overlap_cocycle (v : P.shape.Vertex) (r s t : cover.I₀) :
    pullHom (F := sheafPolynomialModelsPseudofunctor (P.theory v) (P.rank v) (P.degree v).toSheaf)
      (D.overlap r s v).hom
      (pullback.fst (pullback.snd (cover.f r) (cover.f s))
        (pullback.fst (cover.f s) (cover.f t)))
      (pairwiseTripleFirst cover.f r s t) (pairwiseTripleMiddle cover.f r s t) rfl rfl ≫
    pullHom (F := sheafPolynomialModelsPseudofunctor (P.theory v) (P.rank v) (P.degree v).toSheaf)
      (D.overlap s t v).hom
      (pullback.snd (pullback.snd (cover.f r) (cover.f s))
        (pullback.fst (cover.f s) (cover.f t)))
      (pairwiseTripleMiddle cover.f r s t) (pairwiseTripleLast cover.f r s t)
      (pairwiseTriple_middle_eq cover.f r s t) rfl =
    pullHom (F := sheafPolynomialModelsPseudofunctor (P.theory v) (P.rank v) (P.degree v).toSheaf)
      (D.overlap r t v).hom (pairwiseTripleOuter cover.f r s t)
      (pairwiseTripleFirst cover.f r s t) (pairwiseTripleLast cover.f r s t)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) := by
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover s)
  letI : Algebra k Γ(cover.X s, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover s)
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover t)
  letI : Algebra k Γ(cover.X t, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover t)
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r s)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r s)
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover s t)
  letI : Algebra k Γ(pullback (cover.f s) (cover.f t), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover s t)
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r t)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f t), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r t)
  let pr := pairwiseTripleFirst cover.f r s t
  let ps := pairwiseTripleMiddle cover.f r s t
  let pt := pairwiseTripleLast cover.f r s t
  let rs : pairwiseTriple cover.f r s t ⟶ pullback (cover.f r) (cover.f s) :=
    pullback.fst _ _
  let st : pairwiseTriple cover.f r s t ⟶ pullback (cover.f s) (cover.f t) :=
    pullback.snd _ _
  let rt := pairwiseTripleOuter cover.f r s t
  let A := D.model r v
  let B := D.model s v
  let C := D.model t v
  let G := PolynomialBasisFamily.mapRing rs.appTop.hom ((D.comparison r s).matrices v)
  let K := PolynomialBasisFamily.mapRing st.appTop.hom ((D.comparison s t).matrices v)
  let J := PolynomialBasisFamily.mapRing rt.appTop.hom ((D.comparison r t).matrices v)
  have product : J = K * G := D.cocycle r s t v
  exact framedGL_cocycle (A := A.pullback pr) (B := B.pullback ps) (C := C.pullback pt)
    (pullHom (F := sheafPolynomialModelsPseudofunctor (P.theory v) (P.rank v) (P.degree v).toSheaf)
      (D.overlap r s v).hom rs pr ps rfl rfl)
    (pullHom (F := sheafPolynomialModelsPseudofunctor (P.theory v) (P.rank v) (P.degree v).toSheaf)
      (D.overlap s t v).hom st ps pt (pairwiseTriple_middle_eq cover.f r s t) rfl)
    (pullHom (F := sheafPolynomialModelsPseudofunctor (P.theory v) (P.rank v) (P.degree v).toSheaf)
      (D.overlap r t v).hom rt pr pt (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
    (canonicalPulledFrame (P.rank v) A.str.carrier (D.frame r v) pr)
    (canonicalPulledFrame (P.rank v) B.str.carrier (D.frame s v) ps)
    (canonicalPulledFrame (P.rank v) C.str.carrier (D.frame t v) pt)
    G K J product
    (pullHom_framed A B (D.frame r v) (D.frame s v)
      (D.overlap r s v).hom ((D.comparison r s).matrices v) (D.overlap_onSort r s v)
      rs pr ps rfl rfl)
    (pullHom_framed B C (D.frame s v) (D.frame t v)
      (D.overlap s t v).hom ((D.comparison s t).matrices v) (D.overlap_onSort s t v)
      st ps pt (pairwiseTriple_middle_eq cover.f r s t) rfl)
    (pullHom_framed A C (D.frame r v) (D.frame t v)
      (D.overlap r t v).hom ((D.comparison r t).matrices v) (D.overlap_onSort r t v)
      rt pr pt (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))

end RawPairwiseGL
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
