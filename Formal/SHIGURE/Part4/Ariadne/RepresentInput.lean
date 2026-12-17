import Formal.SHIGURE.Part4.Ariadne.RepresentData
import Formal.SHIGURE.Part4.Ariadne.RecodeInputLabels

/-! # Computing input basis changes at actual edges and vertices -/

namespace SHIGURE.Ariadne.Represent
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Module Recode
variable {I I' : V → Type*}
  (b : ∀ x, Basis (I x) k (R.A x)) (c : ∀ x, Basis (I' x) k (R.A x))
  [∀ x, Fintype (I x)]

/-- Step 5. One row of the transformed array at a vertex kernel.
Every coefficient is taken in that vertex's own basis. -/
theorem kernel (x : V) (z : I x →₀ k) (j : I' x) :
    transform (b x) (c x).coord z j = convertAt b c x z j :=
  transform_apply (b x) (c x) z j

variable (C : J → Chart k L H) (S : Set L.Candidate)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

/-- Theorem 11.7, step 5. Compute both entries, including any public
candidate value, in the target kernel of the original edge name. -/
theorem edge (a : Display b C S) (i : J) (d : (C i).U.edges) (j : I' d.val.2.1) :
    let p := pairAt b C S a i d
    let q := pairAt c C S ((Recode.convert b c C S out cover).obj a) i d
    let f := transform (b d.val.2.1) (c d.val.2.1).coord
    (f p.1 j, f p.2 j) = (q.1 j, q.2 j) := by
  dsimp only
  rw [convert_pair]
  exact Prod.ext (kernel b c _ _ _) (kernel b c _ _ _)

/-- Step 5. Every vertex comparison uses the same algorithm, even
when several different labels act trivially on the edge values. -/
theorem vertex {a a' : Display b C S} (f : a ⟶ a') (i : J) (x : (C i).U.vertices) (j : I' x.val) :
    transform (b x.val) (c x.val).coord (labelAt b C S f i x) j =
      labelAt c C S ((Recode.convert b c C S out cover).map f) i x j := by
  rw [convert_label]
  exact kernel b c _ _ _

end SHIGURE.Ariadne.Represent
