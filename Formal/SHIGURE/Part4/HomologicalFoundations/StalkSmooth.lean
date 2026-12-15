import Formal.SHIGURE.Part4.HomologicalFoundations.StalkAlgebra
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkField
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkScalars

/-! # The smooth locus at a rational point (Lemma C.2) -/

noncomputable section
namespace SHIGURE.RationalPoint
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (x : X)
  (hr : Function.Bijective (f.residueFieldMap x).hom)

include hr in
/-- At a rational point, membership in the smooth locus is equivalent to
regularity of the stalk, with dimension taken over its own residue field. -/
theorem smooth_iff_regular_residue :
    letI := finite_presentation f
    x ∈ f.smoothLocus ↔
      ↑(Module.finrank (ResidueField (X.presheaf.stalk x))
        (CotangentSpace (X.presheaf.stalk x))) = ringKrullDim (X.presheaf.stalk x) := by
  letI := finite_presentation f
  have := LocallyOfFiniteType.stalkMap f x
  rw [Scheme.Hom.mem_smoothLocus]
  algebraize [(f.stalkMap x).hom]
  letI : Field ((Spec (CommRingCat.of k)).presheaf.stalk (f x)) :=
    ((baseStalk (f x)).symm.isField (Field.toIsField k)).toField
  exact essFiniteType_iff_regular ((Spec (CommRingCat.of k)).presheaf.stalk (f x))
    (X.presheaf.stalk x) (stalk_residue_bijective f x hr)

/-- Lemma C.2. The dimension of the cotangent space over the actual base
field equals the Krull dimension exactly at the smooth rational points.
Local finite type suffices, with no perfectness assumption on the field. -/
theorem smooth_iff_regular :
    letI := finite_presentation f
    letI := Module.compHom (CotangentSpace (X.presheaf.stalk x)) (pointFieldEquiv f x hr).toRingHom
    x ∈ f.smoothLocus ↔
      ↑(Module.finrank k (CotangentSpace (X.presheaf.stalk x))) =
        ringKrullDim (X.presheaf.stalk x) := by
  letI := finite_presentation f
  letI := Module.compHom (CotangentSpace (X.presheaf.stalk x)) (pointFieldEquiv f x hr).toRingHom
  rw [finrank_comp_equiv (pointFieldEquiv f x hr)]
  exact smooth_iff_regular_residue f x hr

end SHIGURE.RationalPoint
