import Formal.SHIGURE.Part4.Ariadne.CollectSupports
import Formal.SHIGURE.Part4.Ariadne.EliminateActual
import Formal.SHIGURE.Part4.Ariadne.EffectiveMatch

/-! # Decoding one correction from an effective chart of Theorem 11.7 -/

namespace SHIGURE.Ariadne.Collect
open CategoryTheory Quiver Module Blocks Assembly Eliminate
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [DecidableEq k] [∀ x, Module k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (e : L.P.Fixed H)
  {d f : ℕ} (b : Basis (Fin d) k (Partition.Private k L O U R))
  (c : Basis (Fin f) k (Space.C2 k L.P U R))

/-- Theorem 11.7, step 5. In the chart generated from the two supplied
bases, use the stored elimination result on each point. The resulting
function is exactly the local input to the search on edges. -/
theorem join_decode (a : (chart k lin L O U H e b c).Obj) :
    let T := chart k lin L O U H e b c
    let A := actual k lin L O U H e
    let M := Effective.prepare A (List.ofFn b) (List.ofFn c.coord)
    joinAt T (fun _ x y => x + y) (Effective.decode A M (Effective.pair A a.point)) =
      (T.get.obj a).solve.h.val := by
  intro T A M
  exact funext (join_recov T a)

end SHIGURE.Ariadne.Collect
