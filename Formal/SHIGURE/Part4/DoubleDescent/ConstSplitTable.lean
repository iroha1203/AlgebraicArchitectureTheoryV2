import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRead

/-! # Simultaneous constancy on an open neighborhood of each point -/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Copying

universe u v
variable {S T : Scheme.{u}} {X Y Z : Type u}
variable {I : Type v} [Finite I] {D E : I → Type u} [∀ i, Finite (D i)]
  (f : ∀ i, constantCarrier S (D i) ⟶ constantCarrier S (E i))

/-- Intersect the fibers of every entry of every table at the same point.
Finiteness of the output sets is unnecessary here. -/
def neighborhood (s : S) : S.Opens :=
  ⟨⋂ i, ⋂ x, table (f i) x ⁻¹' {read (f i) s x},
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun x =>
      (table (f i) x).isLocallyConstant _⟩

/-- Each neighborhood contains its indexing point. -/
theorem center (s : S) : s ∈ neighborhood f s :=
  Set.mem_iInter.mpr fun _ => Set.mem_iInter.mpr fun _ => rfl

/-- On this open, all state maps are equal to their values at the center. -/
theorem read_eq (s : S) (t : (neighborhood f s).toScheme) (i : I) :
    read (f i) ((neighborhood f s).ι t) = read (f i) s :=
  funext fun x => Set.mem_iInter.mp (Set.mem_iInter.mp t.property i) x

/-- The neighborhoods cover the base, including when the finite family is empty. -/
theorem covers : IsOpenCover (neighborhood f) := by
  apply top_unique
  intro s _
  exact Opens.mem_iSup.mpr ⟨s, center f s⟩

/-- One Zariski cover for all input entries of the entire family. -/
def tableCover : Scheme.OpenCover.{u} S := S.openCoverOfIsOpenCover (neighborhood f) (covers f)

end SHIGURE.ConstSplit
