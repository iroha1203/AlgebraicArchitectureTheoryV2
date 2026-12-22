import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryGluedMaps

/-! # Glued rings from comparison entries (Example 22.2b)

## Implementation notes

The map on the matching-family ring is defined on an arbitrary cover.
For designated covers with unique extension the map already commutes
with the root comparison on records. Applying this square to the arrow
assembled from graphs uses the same coefficient map and context functor
at every chart.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.LocalRecord

open CategoryTheory

variable {m : Mode} {glue : Bool} {L : Type u}

/-- The actual ring comparison on matching-family sections of the reconstructed diagram. -/
def recordGlued {X Y : Record.{u,v} m glue L} (f : X ⟶ Y) (d : Cover X.names.Arrow) :
    letI := X.data.ring
    letI := Y.data.ring
    X.data.raw.glued X.valid.raw d →+*
      Y.data.raw.glued Y.valid.raw
        (d.map f.val.context.arrows) := by
  letI := X.data.ring
  letI := Y.data.ring
  exact f.property.raw.glued X.valid.raw Y.valid.raw d

/-- For an actual chosen cover, this comparison agrees with the recovered root comparison. -/
theorem record_glued_square {A B : Record.{u,v} m true L} (f : A ⟶ B)
    (d : Cover A.names.Arrow) (hd : A.data.coverage.chosen d) :
    letI := A.data.ring
    letI := B.data.ring
    ∀ x, recordGlued f d (A.glueIso d hd x) =
      B.glueIso (d.map f.val.context.arrows) (f.property.coverage.chosen d hd)
        (f.property.raw.quotient d.root x) := by
  letI := A.data.ring
  letI := B.data.ring
  exact f.property.raw.glueIso_natural A.valid.raw B.valid.raw d
    f.property.context.functor (A.valid.coverage d hd).1
    (A.valid.gluing rfl d hd)
    (B.valid.gluing rfl _ (f.property.coverage.chosen d hd))

/-- For local tables the matching-family map is computed on the same assembled
comparison as all its pointwise components. -/
theorem glued_square {A B : LocalRecord.{u,v} m true L} (f : A ⟶ B)
    (d : Cover A.realize.names.Arrow) (hd : A.realize.data.coverage.chosen d) :
    let X := A.realize
    let Y := B.realize
    letI := X.data.ring
    letI := Y.data.ring
    let a : X ⟶ Y := (assembly m true L).map f
    ∀ x, recordGlued a d (X.glueIso d hd x) =
      Y.glueIso (d.map a.val.context.arrows) (a.property.coverage.chosen d hd)
        (a.property.raw.quotient d.root x) :=
  record_glued_square (A := A.realize) (B := B.realize) ((assembly m true L).map f) d hd

end SHIGURE.Reconstruction.Geometry.LocalRecord
