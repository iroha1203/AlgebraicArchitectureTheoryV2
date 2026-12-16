import Formal.SHIGURE.Part4.Ariadne.ReferenceAgreement

/-! # Transporting face comparisons along the suffix in Lemma 11.3

## Implementation notes

A specified comparison need only be vertical over the composite.
Thus it is transported by the strong property over the composite,
whereas the coordinates are transported in the smaller kernel.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

/-- The comparison transported across the suffix of one rewrite. -/
def suffix (f : K.F) (b : Path (K.tgt f) y) : Vertical (p ⋙ q) (X y) :=
  Strong.transport (R.strong_path b) (H.compare f)

/-- The transported comparison acts on the actual suffix. -/
theorem suffix_spec (f : K.F) (b : Path (K.tgt f) y) :
    R.path b ≫ arrow (H.suffix f b) = arrow (H.compare f) ≫ R.path b :=
  Strong.transport_spec _ _

/-- The transported comparison commutes with all kernel elements at the target,
using surjectivity of transport on the smaller kernel. -/
theorem suffix_central (f : K.F) (b : Path (K.tgt f) y) (a : R.A y) :
    R.act a ≫ arrow (H.suffix f b) = arrow (H.suffix f b) ≫ R.act a := by
  obtain ⟨c, rfl⟩ := (H.rho_bijective b).surjective a
  apply Strong.cancel (R.strong_path b)
  · unfold Selection.act
    rw [Functor.map_comp, Functor.map_comp, map_arrow, map_arrow]
  · rw [← Category.assoc, R.rho_spec, Category.assoc, H.suffix_spec, ← Category.assoc,
      H.central, Category.assoc, ← R.rho_spec, ← Category.assoc, ← H.suffix_spec, Category.assoc]

end Frame
end SHIGURE.Ariadne
