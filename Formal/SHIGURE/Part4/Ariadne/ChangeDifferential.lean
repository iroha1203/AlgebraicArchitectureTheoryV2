import Formal.SHIGURE.Part4.Ariadne.ChangeFrame

/-! # Invariance of the differentials under the reference change in Theorem 11.5

For a fixed cochain, every transport in Construction 11.2 is unchanged by
the reference shift. This gives equality of the three differentials on
the full cochain groups, even when the shift is nonzero on fixed edges.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y : V}

namespace Selection
variable (R : Selection p q X) (a : R.C1)

/-- In (11.3) each successive edge transports the accumulated correction
by the same homomorphism after the change of reference. -/
theorem rebase_T (h : R.C1) (c : Path x y) :
    (R.rebase a).T h c = R.T h c := by
  induction c with
  | nil => rfl
  | @cons y z c e ih =>
    exact congrArg (fun u : R.A z => u + h ⟨y, z, e⟩)
      ((R.rebase_rho a e.toPath ((R.rebase a).T h c)).trans
        (congrArg (R.rho e.toPath) ih))

/-- The vertex reidentification in (11.3) uses only the unchanged
transport from the source of each edge. -/
theorem rebase_d0 (b : R.C0) : (R.rebase a).d0 b = R.d0 b := by
  funext e
  exact congrArg (fun u : R.A e.2.1 => b e.2.1 - u) (R.rebase_rho a e.2.2.toPath (b e.1))

/-- Both path corrections in the face difference of (11.3) are invariant. -/
theorem rebase_d1 (K : Cells V) (h : R.C1) :
    (R.rebase a).d1 K h = R.d1 K h := by
  funext f
  exact congrArg₂ (fun u v : R.A (K.tgt f) => u - v)
    (R.rebase_T a h (K.left f)) (R.rebase_T a h (K.right f))

/-- For either orientation in Construction 11.2 the suffix carries
the same signed face value to the final vertex. -/
theorem rebase_weight {K : Cells V} (c : R.C2 K) {l r : Path x y} (e : Step K.toFaces l r) :
    Frame.weight (R.rebase a) (K := K) c e = Frame.weight R (K := K) c e := by
  cases e with
  | positive f _ w => exact R.rebase_rho a w (c f)
  | negative f _ w => exact congrArg (fun u : R.A y => -u) (R.rebase_rho a w (c f))

/-- The sum in Construction 11.2 is invariant for every typed rewrite
sequence by invariance of its individual steps. -/
theorem rebase_total {K : Cells V} (c : R.C2 K) {l r : Path x y} (s : Script K.toFaces l r) :
    Frame.total (R.rebase a) (K := K) c s = Frame.total R (K := K) c s := by
  induction s with
  | nil => rfl
  | cons _ e ih =>
    exact congrArg₂ (fun u v : R.A y => u + v) ih (R.rebase_weight a (K := K) c e)

/-- The two sums for each three-cell in Construction 11.2 give
the same differential after the reference change of Theorem 11.5. -/
theorem rebase_d2 (K : Cells V) (c : R.C2 K) :
    (R.rebase a).d2 K c = R.d2 K c := by
  funext g
  exact congrArg₂ (fun u v : R.A (K.finish g) => u - v)
    (R.rebase_total a (K := K) c (K.upper g)) (R.rebase_total a (K := K) c (K.lower g))

end Selection
end SHIGURE.Ariadne
