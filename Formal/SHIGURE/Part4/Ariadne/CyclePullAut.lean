import Formal.SHIGURE.Part4.Ariadne.CyclePullArrows
import Formal.SHIGURE.Part4.Ariadne.CycleClassData

/-! # Automorphisms of the ordinary homotopy pullback in Example 11.16

## Implementation notes

The comparison isomorphism can vary even at empty scope. Keeping the two
local translations in its square lets us cancel the seam at any object.
Passing to the set of components first would discard these translations.
-/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower CategoryTheory

variable (T : A ≃ₗ[F] A) (a : Ordinary T)

/-- Example 11.16 API. For an endomorphism the two restrictions coincide
after cancelling the common seam, forcing a fixed diagonal translation. -/
private theorem pull_diagonal_fixed (p : Compatible T a a) :
    p.val.1 = p.val.2 ∧ p.val.2 = T p.val.2 := by
  have h : (p.val.1, p.val.1) = (T p.val.2, p.val.2) :=
    add_left_cancel ((add_comm (seam T a) (p.val.1, p.val.1)).trans p.property)
  have he : p.val.1 = p.val.2 := congrArg Prod.snd h
  exact ⟨he, he.symm.trans (congrArg Prod.fst h)⟩

/-- Example 11.16 API. Each fixed vector gives a compatible pair of
translations independently of the chosen seam. -/
private def pullStabilizer : Compatible T a a ≃ Fixed T where
  toFun p := ⟨p.val.2, (mem_fixed T _).mpr (pull_diagonal_fixed T a p).2⟩
  invFun v := ⟨(v.val, v.val), by
    change (v.val, v.val) + seam T a = seam T a + (T v.val, v.val)
    rw [← (mem_fixed T v.val).mp v.property, add_comm]⟩
  left_inv p := Subtype.ext (Prod.ext (pull_diagonal_fixed T a p).1.symm rfl)
  right_inv _ := rfl

/-- Example 11.16 API. Invertibility on both sides upgrades each actual
endomorphism in the categorical pullback to an automorphism. -/
private def pullAutHom : Aut a ≃ (a ⟶ a) where
  toFun g := g.hom
  invFun g := by
    letI := invertible T g
    exact asIso g
  left_inv _ := Iso.ext rfl
  right_inv _ := rfl

/-- Example 11.16. At empty scope the automorphism group of every object
of the ordinary homotopy pullback is the additive kernel of 1-T. -/
def pullAut : Aut a ≃* Multiplicative (Fixed T) where
  toEquiv := (pullAutHom T a).trans ((comparisons T a a).trans
    ((pullStabilizer T a).trans Multiplicative.ofAdd))
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact (side_comp T ∅ true h.hom.snd g.hom.snd).trans (add_comm _ _)

/-- Example 11.16 API. The return side reads the fixed vector of `pullAut`. -/
theorem pullAut_apply (g : Aut a) :
    (pullAut T a g).toAdd.val = (comparisons T a a g.hom).val.2 := rfl

/-- Example 11.16 API. The inverse of `pullAut` translates both sides
by the given fixed vector. -/
theorem pullAut_symm_apply (v : Fixed T) :
    (comparisons T a a ((pullAut T a).symm (Multiplicative.ofAdd v)).hom).val =
      (v.val, v.val) :=
  congrArg Subtype.val ((comparisons T a a).apply_symm_apply
    ((pullStabilizer T a).symm v))

end SHIGURE.Ariadne.RoundTrip
