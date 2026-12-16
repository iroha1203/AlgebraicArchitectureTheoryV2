import Formal.SHIGURE.Part4.Ariadne.ReferenceTransport

/-! # Face comparisons for actual reference paths in Setting 11.1

## Implementation notes

Keep the comparison as a specified upper automorphism, not a kernel
element. Only the corrected pair of paths must agree under the first
projection. The comparison need only centralize the kernel. The
condition on three-cells will concern composites of these actual maps.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

/-- The face data and the additional edge hypothesis of Setting 11.1. -/
structure Frame (K : Cells V) (R : Selection p q X) where
  /-- Bijectivity of the homomorphisms already constructed on edges. -/
  bijective : ∀ e, Function.Bijective (R.edgeRho e)
  /-- Specified automorphism comparing the paths at the target. -/
  compare : ∀ f : K.F, Vertical (p ⋙ q) (X (K.tgt f))
  /-- Comparison aligns the first projections. -/
  aligns : ∀ f, p.map (R.path (K.left f) ≫ arrow (compare f)) = p.map (R.path (K.right f))
  /-- Centralization of the kernel, without centrality in the full group. -/
  central : ∀ f (a : R.A (K.tgt f)), R.act a ≫ arrow (compare f) = arrow (compare f) ≫ R.act a

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

include H in
/-- Edge bijectivity implies path bijectivity in travel order. -/
theorem rho_bijective (a : Path x y) : Function.Bijective (R.rho a) := by
  induction a with
  | nil =>
    have e : ⇑(R.rho (.nil : Path x x)) = id := funext R.rho_nil
    rw [e]
    exact Function.bijective_id
  | @cons y z b e ih =>
    have he : ⇑(R.rho (b.cons e)) = R.edgeRho ⟨y, z, e⟩ ∘ R.rho b :=
      funext fun c => R.rho_comp b e.toPath c
    rw [he]
    exact (H.bijective ⟨y, z, e⟩).comp ih

/-- Path transport as a group isomorphism. -/
def rhoEquiv (a : Path x y) : R.A x ≃+ R.A y :=
  AddEquiv.ofBijective (R.rho a) (H.rho_bijective a)

/-- The group isomorphism retains the actual action of (11.1). -/
theorem rhoEquiv_apply (a : Path x y) (b : R.A x) : H.rhoEquiv a b = R.rho a b := rfl

end Frame
end SHIGURE.Ariadne
