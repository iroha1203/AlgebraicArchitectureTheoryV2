import Formal.SHIGURE.Part4.Ariadne.AffineTowerTransport
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorData

/-! # Factoring primitive affine operations in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory Subdivision
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- The actual transport through either segment is computed by
the linear part, including for maps moving the origin. -/
theorem through (f : A ≃ᵃ[k] A) (h : Strong (linear k A) (show point k A ⟶ point k A from f))
    (a : A) : Strong.transport h (translate k a) = translate k (f.linear a) := by
  apply Strong.cancel_vertical h
  rw [Strong.transport_spec]
  exact move f a

/-- The linear inverse of each factor suffices for the required
bijectivity on the entire vertical subgroup. -/
theorem through_bijective (f : A ≃ᵃ[k] A)
    (h : Strong (linear k A) (show point k A ⟶ point k A from f)) :
    Function.Bijective (Strong.transport h) := by
  have eq : ⇑(Strong.transport h) =
      translate k ∘ f.linear ∘ (vector (k := k) (A := A)) := by
    funext a
    exact (congrArg (Strong.transport h) (translate_vector a)).symm.trans (through f h _)
  rw [eq]
  have b : Function.Bijective (translate k (A := A)) :=
    Function.bijective_iff_has_inverse.mpr ⟨vector, vector_translate, translate_vector⟩
  have c : Function.Bijective (vector (k := k) (A := A)) :=
    Function.bijective_iff_has_inverse.mpr ⟨translate k, translate_vector, vector_translate⟩
  exact b.comp (f.linear.bijective.comp c)

variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
  (e : Edge V) (f g : A ≃ᵃ[k] A) (comp : g * f = R e)

/-- Theorem 11.13 supplies the input of Theorem 11.12 from
two actual affine maps composing to the chosen reference edge. -/
def factor : Factor (selection L R) e where
  middle := point k A
  left := f
  right := g
  comp := comp.trans (base L R e).symm
  strongLeft := Strong.iso _ (upper f).val
  strongRight := Strong.iso _ (upper g).val
  lowerLeft := Strong.iso _ ((linear k A).mapIso (upper f).val)
  lowerRight := Strong.iso _ ((linear k A).mapIso (upper g).val)
  bijLeft := through_bijective f _
  bijRight := through_bijective g _

end SHIGURE.Ariadne.AffineTower
