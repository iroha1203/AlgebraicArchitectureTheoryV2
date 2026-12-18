import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionWords
import Formal.SHIGURE.Part4.Ariadne.PieceAction

/-! # Finite dependence of equations (11.1) to (11.3) in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne Ariadne.LocalKernel
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} (c : Cover K) (R : Selection p q X) {x y : V}

/-- Each transport uses the two retained endpoints. All corrected
paths and their sums use only the edge values at that same stage. -/
theorem path_stage (a : Path x y) :
    ∃ n, Along (c.part n).edges a ∧
      (∀ z : R.A x, R.path a ≫ R.act (R.rho a z) = R.act z ≫ R.path a) ∧
      (∀ h : R.C1, Operations.path ((c.part n).adjusted R ((c.part n).cut1 R h)) a =
        Operations.path (R.adjusted h) a) ∧
      ∀ h k : R.C1, (c.part n).cut1 R h = (c.part n).cut1 R k → R.T h a = R.T k a := by
  obtain ⟨n,_,_,ha⟩ := c.exists_along a
  exact ⟨n,ha,R.rho_spec a,fun h => (c.part n).adjusted_path R h a ha,
    fun _ _ e => (c.part n).T_local R e a ha⟩

/-- A finite script never requires an infinite sum in the three-cell
differential. Only the face coordinates in one piece contribute. -/
theorem script_stage {a b : Path x y} (d : Script K.toFaces a b) :
    ∃ n, During (c.part n).edges (c.part n).faces d ∧
      ∀ h k : R.C2 K, (c.part n).cut2 R h = (c.part n).cut2 R k →
        Frame.total R (K := K) h d = Frame.total R (K := K) k d := by
  obtain ⟨n,_,_,_,_,hd⟩ := c.exists_during d
  exact ⟨n,hd,fun _ _ e => (c.part n).total_local R e d hd⟩

end SHIGURE.Exhaustion
