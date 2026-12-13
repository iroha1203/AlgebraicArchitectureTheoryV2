import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterMatrix

/-! # Original parameters commute with the geometric overlap GL -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies PolynomialCandidatePointOverlap

/-- Identify the affine test of a map over the base with its section map to restrict Definition 8.5
columns. -/
private theorem affineProjection_sectionMap {k : Type u} [CommRing k]
    {X Y : Over (Spec (.of k))} (f : Y ⟶ X) :
    letI := SHIGURE.globalSectionsAlgebra X
    letI := SHIGURE.globalSectionsAlgebra Y
    (SHIGURE.specOverPointEquiv Y Γ(X.left, ⊤) (f ≫ affineTest X)).toRingHom =
      f.left.appTop.hom := by
  letI := SHIGURE.globalSectionsAlgebra X
  letI := SHIGURE.globalSectionsAlgebra Y
  change (SHIGURE.specGlobalHom (f.left ≫ X.left.toSpecΓ)).hom = f.left.appTop.hom
  exact originalAffineTest_sectionMap f.left

/-- Use the rank-one source frames and the comparison of columns to prove the Proposition 7.9
parameter square. -/
private theorem parameterSquare_of_columns {Y : Scheme.{u}} {m : ℕ}
    {A A' B B' : Y.Modules}
    (a : A ≅ Marked.freeModuleSheaf Y 1) (b : A' ≅ Marked.freeModuleSheaf Y 1)
    (c : Marked.freeModuleSheaf Y m ≅ B) (d : Marked.freeModuleSheaf Y m ≅ B')
    (L : A ⟶ B) (K : A' ⟶ B') (G : B ⟶ B')
    (column : freeSheafLinearMapMatrixEquiv Y m m (c.hom ≫ G ≫ d.inv) *
        freeSheafLinearMapMatrixEquiv Y 1 m (a.inv ≫ L ≫ c.inv) =
      freeSheafLinearMapMatrixEquiv Y 1 m (b.inv ≫ K ≫ d.inv)) :
    L ≫ G = (a ≪≫ b.symm).hom ≫ K := by
  have source : a.inv ≫ (a ≪≫ b.symm).hom ≫ b.hom = 𝟙 (Marked.freeModuleSheaf Y 1) := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  apply (rawFrameSquare_iff a.symm c b.symm d L K (a ≪≫ b.symm).hom G).2
  apply (freeSheafLinearMapMatrixEquiv Y 1 m).injective
  rw [freeSheafLinearMapMatrix_comp, freeSheafLinearMapMatrix_comp]
  change freeSheafLinearMapMatrixEquiv Y m m (c.hom ≫ G ≫ d.inv) *
      freeSheafLinearMapMatrixEquiv Y 1 m (a.inv ≫ L ≫ c.inv) =
    freeSheafLinearMapMatrixEquiv Y 1 m (b.inv ≫ K ≫ d.inv) *
      freeSheafLinearMapMatrixEquiv Y 1 1 (a.inv ≫ (a ≪≫ b.symm).hom ≫ b.hom)
  have identity : freeSheafLinearMapMatrixEquiv Y 1 1 (𝟙 (Marked.freeModuleSheaf Y 1)) = 1 :=
    freeSheafLinearMapMatrix_id Y 1
  rw [source, identity, Matrix.mul_one]
  exact column

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (p : P.Parameter)

local notation "w" => P.parameterVertex p
local notation "s" => P.parameterSort p
local notation "n" => P.rank w s

/-- Pull the given frame at the Definition 8.5 parameter sort to a test for reading the restricted
column. -/
private abbrev parameterTargetFrame {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r) :=
  canonicalPulledFrame (P.rank w) (D.model r w).str.carrier (D.frame r w) f s

/-- The actual pulled parameter in the standard source line and original
pulled vertex frame reads the restricted original parameter coordinates. -/
theorem parameter_pullback_matrix {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r) :
    freeSheafLinearMapMatrixEquiv Y 1 n
      ((freeModuleSheafPullbackIso f 1).inv ≫ (Scheme.Modules.pullback f).map (D.parameter p r) ≫
        (canonicalPulledFrame (P.rank w) (D.model r w).str.carrier (D.frame r w) f s).inv) =
      (fun i (_ : Fin 1) => f.appTop.hom ((D.chartNativeData r).parameters p i) : Matrix _ (Fin 1) _) := by
  have normalized :
      (freeModuleSheafPullbackIso f 1).inv ≫ (Scheme.Modules.pullback f).map (D.parameter p r) ≫
          (parameterTargetFrame D p r f).inv =
        canonicalFreePull f 1 n (D.parameter p r ≫ (D.frame r w s).inv) := by
    simp only [parameterTargetFrame, canonicalPulledFrame, canonicalFreePull, Iso.trans_inv,
      Iso.symm_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  simp only [normalized, canonicalFreePull_matrix, D.parameter_framed_matrix]
  rfl

/-- Restrict the first chart's parameter along the first overlap projection in the Proposition 7.9
square. -/
private abbrev parameterLeft (r l : cover.I₀) := pullback.fst (cover.f r) (cover.f l)
/-- Use the second projection for the target column and its free line in the Proposition 7.9 overlap
square. -/
private abbrev parameterRight (r l : cover.I₀) := pullback.snd (cover.f r) (cover.f l)

/-- The actual pullback of the local parameter and the original transition
commute on the geometric double overlap. The fixed source line is compared
by its standard free-sheaf pullback isomorphisms. -/
theorem geometricParameterSquare (r l : cover.I₀) :
    (Scheme.Modules.pullback (parameterLeft r l)).map (D.parameter p r) ≫
        (D.overlap r l w).hom.onSort s =
      ((freeModuleSheafPullbackIso (parameterLeft r l) 1) ≪≫
        (freeModuleSheafPullbackIso (parameterRight r l) 1).symm).hom ≫
        (Scheme.Modules.pullback (parameterRight r l)).map (D.parameter p l) := by
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover l)
  letI : Algebra k Γ(cover.X l, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover l)
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  let Y := (pairTest T cover r l).left
  let u := parameterLeft r l
  let v := parameterRight r l
  let A : Y.Modules := (Scheme.Modules.pullback u).obj (Marked.freeModuleSheaf (cover.X r) 1)
  let A' : Y.Modules := (Scheme.Modules.pullback v).obj (Marked.freeModuleSheaf (cover.X l) 1)
  let B : Y.Modules := (Scheme.Modules.pullback u).obj ((D.model r w).str.carrier s)
  let B' : Y.Modules := (Scheme.Modules.pullback v).obj ((D.model l w).str.carrier s)
  let a : A ≅ Marked.freeModuleSheaf Y 1 := freeModuleSheafPullbackIso u 1
  let b : A' ≅ Marked.freeModuleSheaf Y 1 := freeModuleSheafPullbackIso v 1
  let c : Marked.freeModuleSheaf Y n ≅ B := parameterTargetFrame D p r u
  let d : Marked.freeModuleSheaf Y n ≅ B' := parameterTargetFrame D p l v
  let L : A ⟶ B := (Scheme.Modules.pullback u).map (D.parameter p r)
  let K : A' ⟶ B' := (Scheme.Modules.pullback v).map (D.parameter p l)
  let G : B ⟶ B' := (D.overlap r l w).hom.onSort s
  let M := (D.comparison r l).matrices w
  have Mread : G = c.inv ≫ (polynomialBasisSheafAutomorphismMulEquiv Y (P.rank w) M s).hom ≫ d.hom :=
    D.overlap_onSort r l w s
  let matrix : Matrix (Fin n) (Fin n) Γ(Y, ⊤) := M.matrices s
  let geomMatrix : Matrix (Fin n) (Fin n) Γ(Y, ⊤) :=
    freeSheafLinearMapMatrixEquiv Y n n (c.hom ≫ G ≫ d.inv)
  have Gread : geomMatrix = matrix := by
    change freeSheafLinearMapMatrixEquiv Y n n (c.hom ≫ G ≫ d.inv) = matrix
    rw [Mread]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    exact (freeSheafLinearMapMatrix_automorphism Y n
      (polynomialBasisSheafAutomorphismMulEquiv Y (P.rank w) M s)).trans
      (congrArg Units.val ((RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv Y n).apply_symm_apply (M s)))
  let leftMap := pairLeft T cover r l ≫ affineTest (PolynomialEvaluationChart.coverTest T cover r)
  let rightMap := pairRight T cover r l ≫ affineTest (PolynomialEvaluationChart.coverTest T cover l)
  let f := SHIGURE.specOverPointEquiv (pairTest T cover r l) Γ(cover.X r, ⊤) leftMap
  let g := SHIGURE.specOverPointEquiv (pairTest T cover r l) Γ(cover.X l, ⊤) rightMap
  have hf : f.toRingHom = u.appTop.hom := affineProjection_sectionMap (pairLeft T cover r l)
  have hg : g.toRingHom = v.appTop.hom := affineProjection_sectionMap (pairRight T cover r l)
  let leftColumn (h : Γ(cover.X r, ⊤) →+* Γ(Y, ⊤)) : Matrix (Fin n) (Fin 1) Γ(Y, ⊤) :=
    Matrix.of (fun j _ => h ((D.chartNativeData r).parameters p j))
  let rightColumn (h : Γ(cover.X l, ⊤) →+* Γ(Y, ⊤)) : Matrix (Fin n) (Fin 1) Γ(Y, ⊤) :=
    Matrix.of (fun j _ => h ((D.chartNativeData l).parameters p j))
  have column : matrix * leftColumn f.toRingHom = rightColumn g.toRingHom :=
    (D.comparison r l).parameterColumn p
  let I := leftColumn u.appTop.hom
  let J := rightColumn v.appTop.hom
  have restricted : matrix * I = J :=
    (congrArg (fun h => matrix * leftColumn h) hf).symm.trans
      (column.trans (congrArg rightColumn hg))
  let geomLeft : Matrix (Fin n) (Fin 1) Γ(Y, ⊤) :=
    freeSheafLinearMapMatrixEquiv Y 1 n (a.inv ≫ L ≫ c.inv)
  let geomRight : Matrix (Fin n) (Fin 1) Γ(Y, ⊤) :=
    freeSheafLinearMapMatrixEquiv Y 1 n (b.inv ≫ K ≫ d.inv)
  have Lread : geomLeft = I := parameter_pullback_matrix D p r u
  have Kread : geomRight = J := parameter_pullback_matrix D p l v
  have framedColumn : geomMatrix * geomLeft = geomRight := by
    calc
      _ = matrix * I := congrArg₂
        (fun (M : Matrix (Fin n) (Fin n) Γ(Y, ⊤)) (I : Matrix (Fin n) (Fin 1) Γ(Y, ⊤)) =>
          M * I) Gread Lread
      _ = J := restricted
      _ = _ := Kread.symm
  change L ≫ G = (a ≪≫ b.symm).hom ≫ K
  refine parameterSquare_of_columns (Y := Y) (m := n) (A := A) (A' := A') (B := B) (B' := B')
    a b c d L K G ?_
  change geomMatrix * geomLeft = geomRight
  exact framedColumn

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
