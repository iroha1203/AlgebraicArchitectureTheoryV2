import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverAtlas
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasMap
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalLow
import Formal.SHIGURE.Part4.Ariadne.ConnectData
import Formal.SHIGURE.Part4.Ariadne.CompareLowData

/-! # The positive defect and its image in the total complex -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)

open LocalKernel
variable [Finite I] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  (P : Closed K) {R : Selection p q X} (H : Frame K R)
variable [LinearOrder I] (h : Closed.Covers U)
open HomologicalComplex Recovery
variable (e : P.Fixed H) (a : H.Coherent)

/-- The prescribed face defect from Construction 11.2 in the native complex. -/
def residual : (P.relative H).X 2 := ULift.up (P.defect H e)

/-- The image is zero off the local face component, and that component
is exactly the prescribed defect restricted to each piece. -/
theorem face :
    (atlas U P H).compare.f 2 (residual P H e) =
      ((0 : (atlas U P H).grid.X 2 0),(0 : (atlas U P H).grid.X 1 1),
        fun b : Simplex I 0 =>
          ULift.up (LocalKernel.defect P (part U (overlap (sets U) b)) H e)) := rfl

/-- Take the actual class of the image cocycle, using the positive sign. -/
def marked : (atlas U P H).grid.total.homology 2 :=
  Gap.cls _ 2 ((atlas U P H).compare.f 2 (residual P H e))
    (Recovery.closed _ _ (Connect.closed P H e a))

/-- The same comparison on cohomology carries the specified class. -/
theorem marked_eq :
    homologyMap (atlas U P H).compare 2 (Connect.defectClass P H e a) = marked U P H e a :=
  project_map _ _ ⟨residual P H e,Connect.closed P H e a⟩



end SHIGURE.Ariadne.CellCover
