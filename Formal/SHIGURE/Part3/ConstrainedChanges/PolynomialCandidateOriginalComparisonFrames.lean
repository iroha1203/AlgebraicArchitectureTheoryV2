import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapRawFreeSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedMarkFrame

/-! # Geometric squares of original framed GL comparisons -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateComparisonFrames

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open RealizationFamilies RealizationFamilies.Quotient PolynomialCandidatePointOverlap
  PolynomialCandidatePointPairwise.RawPairwiseGL

/-- The finite-index transport uses the specified equality of the two ranks. -/
def rankCastGL {R : Type u} [CommRing R] {m n : ℕ} (same : n = m)
    (G : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin m) R :=
  same ▸ G

/-- Transport a chosen frame along the same specified rank equality. -/
def rankFrame {X : Scheme.{u}} {m n : ℕ} {A : X.Modules} (same : n = m)
    (a : Marked.freeModuleSheaf X n ≅ A) : Marked.freeModuleSheaf X m ≅ A :=
  eqToIso (congrArg (Marked.freeModuleSheaf X) same.symm) ≪≫ a

/-- Rank transport commutes with the actual pulled frame. -/
theorem pullFrame_rankFrame {X Y : Scheme.{u}} (f : Y ⟶ X) {m n : ℕ} {A : X.Modules}
    (same : n = m) (a : Marked.freeModuleSheaf X n ≅ A) :
    pullFreeFrame f (rankFrame same a) = rankFrame same (pullFreeFrame f a) := by
  cases same
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans]

/-- Realize a GL matrix over global sections on the free sheaf before changing frames in Proposition
7.9. -/
private abbrev freeBasisIso (X : Scheme.{u}) (m : ℕ)
    (G : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤)) : Aut (Marked.freeModuleSheaf X m) :=
  (freeSheafAutomorphismMulEquiv X m).symm G

/-- Realize a literal GL component in two independent actual frames. -/
def frameGL {X : Scheme.{u}} {m : ℕ} {A B : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X m ≅ B)
    (G : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤)) : A ≅ B :=
  a.symm ≪≫ freeBasisIso X m G ≪≫ b

/-- Uniform rank relabeling on both frames is the prescribed cast of the
same original matrix, with the same actual source and target modules. -/
theorem frameGL_rankFrame {X : Scheme.{u}} {m n : ℕ} {A B : X.Modules}
    (same : n = m) (a : Marked.freeModuleSheaf X n ≅ A) (b : Marked.freeModuleSheaf X n ≅ B)
    (G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    frameGL (rankFrame same a) (rankFrame same b) (rankCastGL same G) = frameGL a b G := by
  cases same
  simp only [rankCastGL, rankFrame, eqToIso_refl, Iso.refl_trans]

/-- Actual pullback of a framed GL is the entrywise pullback of the
original basis matrix in the two canonical pulled frames. -/
theorem frameGL_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) {m : ℕ} {A B : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X m ≅ B)
    (G : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤)) :
    (Scheme.Modules.pullback f).map (frameGL a b G).hom =
      (frameGL (pullFreeFrame f a) (pullFreeFrame f b) (Matrix.GeneralLinearGroup.map f.appTop.hom G)).hom := by
  let eX := freeSheafAutomorphismMulEquiv X m
  let eY := freeSheafAutomorphismMulEquiv Y m
  let g : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤) →*
      Matrix.GeneralLinearGroup (Fin m) Γ(Y, ⊤) := Matrix.GeneralLinearGroup.map f.appTop.hom
  have auto : freeSheafAutomorphismPullback f m (freeBasisIso X m G) =
      freeBasisIso Y m (g G) := by
    apply eY.injective
    have h := freeSheafAutomorphismEquiv_natural f m (freeBasisIso X m G)
    exact h.trans ((congrArg g (eX.apply_symm_apply G)).trans (eY.apply_symm_apply (g G)).symm)
  change (Scheme.Modules.pullback f).map (a.symm ≪≫ freeBasisIso X m G ≪≫ b).hom =
    ((pullFreeFrame f a).symm ≪≫ freeBasisIso Y m (g G) ≪≫ pullFreeFrame f b).hom
  rw [← auto]
  simp only [pullFreeFrame, freeSheafAutomorphismPullback, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- Cancel the two chosen frames in frameGL to compare composites on a common free sheaf in
Proposition 7.9. -/
private theorem normalize_frameGL {X : Scheme.{u}} {m : ℕ} {A B : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X m ≅ B)
    (G : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤)) :
    a.hom ≫ (frameGL a b G).hom ≫ b.inv = (freeBasisIso X m G).hom := by
  simp only [frameGL, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Read the matrix of the induced free sheaf automorphism for the square test of Proposition 7.9.
-/
private theorem freeBasisIso_matrix (X : Scheme.{u}) (m : ℕ)
    (G : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤)) :
    freeSheafLinearMapMatrixEquiv X m m (freeBasisIso X m G).hom = G.val :=
  (freeSheafLinearMapMatrix_automorphism X m (freeBasisIso X m G)).trans
    (congrArg Units.val ((freeSheafAutomorphismMulEquiv X m).apply_symm_apply G))

/-- The complete square in four actual frames is equivalent to its original
matrix product equation, with the later state map multiplying on the left. -/
theorem frameGL_square_iff {X : Scheme.{u}} {m : ℕ} {A B A' B' : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X m ≅ B)
    (a' : Marked.freeModuleSheaf X m ≅ A') (b' : Marked.freeModuleSheaf X m ≅ B')
    (G H U V : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤)) :
    (frameGL a b G).hom ≫ (frameGL b b' V).hom =
        (frameGL a a' U).hom ≫ (frameGL a' b' H).hom ↔ V * G = H * U := by
  rw [rawFrameSquare_iff a b a' b', normalize_frameGL, normalize_frameGL,
    normalize_frameGL, normalize_frameGL]
  constructor
  · intro h
    apply Units.ext
    have eq := congrArg (freeSheafLinearMapMatrixEquiv X m m) h
    rwa [freeSheafLinearMapMatrix_comp, freeSheafLinearMapMatrix_comp,
      freeBasisIso_matrix, freeBasisIso_matrix, freeBasisIso_matrix, freeBasisIso_matrix] at eq
  · intro h
    apply (freeSheafLinearMapMatrixEquiv X m m).injective
    rw [freeSheafLinearMapMatrix_comp, freeSheafLinearMapMatrix_comp,
      freeBasisIso_matrix, freeBasisIso_matrix, freeBasisIso_matrix, freeBasisIso_matrix]
    exact congrArg Units.val h

/-- The original rectangular matrix relation generates the actual square
for an arbitrary mixed arrow, in the same four independent frames. -/
theorem frameGL_rectangularSquare {X : Scheme.{u}} {m n : ℕ} {A B A' B' : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X n ≅ B)
    (a' : Marked.freeModuleSheaf X m ≅ A') (b' : Marked.freeModuleSheaf X n ≅ B')
    (H : A ⟶ B) (K : A' ⟶ B')
    (U : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤))
    (V : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤))
    (raw : V.val * freeChartLinearMapMatrixEquiv a b H =
      freeChartLinearMapMatrixEquiv a' b' K * U.val) :
    H ≫ (frameGL b b' V).hom = (frameGL a a' U).hom ≫ K := by
  apply (rawFrameSquare_iff a b a' b' H K (frameGL a a' U).hom (frameGL b b' V).hom).2
  rw [normalize_frameGL a a' U, normalize_frameGL b b' V]
  apply (freeSheafLinearMapMatrixEquiv X m n).injective
  rw [freeSheafLinearMapMatrix_comp, freeSheafLinearMapMatrix_comp,
    freeBasisIso_matrix, freeBasisIso_matrix]
  exact raw

/-- An actual square in four independent frames holds exactly when its
rectangular matrices satisfy the ordered product equation. -/
theorem frameGL_rectangularSquare_iff {X : Scheme.{u}} {m n : ℕ} {A B A' B' : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X n ≅ B)
    (a' : Marked.freeModuleSheaf X m ≅ A') (b' : Marked.freeModuleSheaf X n ≅ B')
    (H : A ⟶ B) (K : A' ⟶ B')
    (U : Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤))
    (V : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    H ≫ (frameGL b b' V).hom = (frameGL a a' U).hom ≫ K ↔
      V.val * freeChartLinearMapMatrixEquiv a b H =
        freeChartLinearMapMatrixEquiv a' b' K * U.val := by
  constructor
  · intro square
    have normalized :=
      (rawFrameSquare_iff a b a' b' H K (frameGL a a' U).hom (frameGL b b' V).hom).1 square
    rw [normalize_frameGL a a' U, normalize_frameGL b b' V] at normalized
    have matrix := congrArg (freeSheafLinearMapMatrixEquiv X m n) normalized
    rwa [freeSheafLinearMapMatrix_comp, freeSheafLinearMapMatrix_comp,
      freeBasisIso_matrix, freeBasisIso_matrix] at matrix
  · exact frameGL_rectangularSquare a b a' b' H K U V

end SHIGURE.ConstrainedChanges.PolynomialCandidateComparisonFrames
