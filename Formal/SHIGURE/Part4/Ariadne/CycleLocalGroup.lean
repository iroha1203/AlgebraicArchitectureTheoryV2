import Formal.SHIGURE.Part4.Ariadne.CycleLocalOverlap

/-! # The overlap groupoid of Example 11.16 has automorphism group A ⊕ A -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower CategoryTheory

variable (T : A ≃ₗ[F] A)

/-- Example 11.16 API. Composition adds the translations independently
at the two shared vertices. -/
theorem seam_comp {a b c : Shared T} (f : a ⟶ b) (g : b ⟶ c) :
    seamHom T a c (f ≫ g) = seamHom T a b f + seamHom T b c g := by
  have component (x : overlap.vertices) :
      vector ((f ≫ g).app x) = vector (f.app x) + vector (g.app x) := by
    change ((kernel F A).symm ((f ≫ g).app x)).toAdd = _
    rw [LocalReident.comp_app, map_mul]
    exact add_comm (vector (g.app x)) (vector (f.app x))
  exact Prod.ext (component ⟨.s, trivial, trivial⟩) (component ⟨.t, trivial, trivial⟩)

/-- Example 11.16. At the unique shared object all pairs of translations
survive as automorphisms, with the additive group law. -/
def seamAut (a : Shared T) : Aut a ≃* Multiplicative (A × A) where
  toEquiv := (Groupoid.isoEquivHom a a).trans ((seamHom T a a).trans Multiplicative.ofAdd)
  map_mul' f g := by
    apply Multiplicative.toAdd.injective
    change seamHom T a a (g.hom ≫ f.hom) = seamHom T a a f.hom + seamHom T a a g.hom
    rw [seam_comp, add_comm]

/-- Example 11.16 API. The identity comparison contributes no shift
at either shared vertex. -/
theorem seam_id (a : Shared T) : seamHom T a a (𝟙 a) = 0 :=
  congrArg Multiplicative.toAdd (map_one (seamAut T a))

end SHIGURE.Ariadne.RoundTrip
