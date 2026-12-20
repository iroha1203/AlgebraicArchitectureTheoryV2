import Formal.SHIGURE.Part6.ObservationSufficiency.Sections

/-! # Changing coefficients in the realizable image

## Implementation notes

With realizations indexed by coefficients, a natural observation is
given on all realizations. Its image also varies functorially. For the
map on the image we use the original value map, so the construction
requires no choice of a lift and makes no surjectivity assumption.
-/

open CategoryTheory
universe u v w
namespace SHIGURE.Query

variable {R : Type v} [Category.{w} R] {X B : R ⥤ Type u} (q : X ⟶ B)

/-- The actual range in each coefficient ring, acted on by the
transport of values of Proposition 20.2. -/
def valueImage : R ⥤ Type u where
  obj i := Set.range (q.app i)
  map {i j} f b := ⟨B.map f b.val, by
    obtain ⟨x, hx⟩ := b.property
    exact ⟨X.map f x, (FunctorToTypes.naturality X B q f x).trans
      (congrArg (B.map f) hx)⟩⟩
  map_id i := by
    funext b
    exact Subtype.ext (FunctorToTypes.map_id_apply B b.val)
  map_comp f g := by
    funext b
    exact Subtype.ext (FunctorToTypes.map_comp_apply B f g b.val)

/-- The original observation with its value sort restricted to its image. -/
def toValueImage : X ⟶ valueImage q where
  app i := Set.rangeFactorization (q.app i)
  naturality i j f := by
    funext x
    exact Subtype.ext (FunctorToTypes.naturality X B q f x)

/-- Inclusion of the realizable readings into all readings. -/
def fromValueImage : valueImage q ⟶ B where
  app _ := Subtype.val
  naturality _ _ _ := rfl

/-- The two natural maps factor the observation on every coefficient
ring. They use its given comparisons under composition. -/
theorem image_factor : toValueImage q ≫ fromValueImage q = q := by
  ext i x
  rfl

/-- Only realizable values are kept, even over an empty space of inputs. -/
theorem toValueImage_surjective (i : R) : Function.Surjective ((toValueImage q).app i) := by
  rintro ⟨b, x, rfl⟩
  exact ⟨x, rfl⟩

end SHIGURE.Query
