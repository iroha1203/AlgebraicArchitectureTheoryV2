import Formal.SHIGURE.Part7.LocalReconstruction.GeometryClassRecovery
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedExamples

/-! # Recovering a signed comparison after forgetting choices (Example 22.2b)

## Implementation notes

The signed projection is read at its original endpoints for both raw
conventions and both settings of the diagram test. Erasure is a functor,
so an inverse of a class would also invert its principal comparison.
Working first with arbitrary choices keeps this argument independent of
the dependent graph formats. The class of the projection is tested in both
comparison formats. The invariant
only takes the value `none`, so permuting the two unobserved values
changes a representative while preserving the principal comparison.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

namespace Examples

/-- Read the signed projection of Example 22.2b with the cover and its
chosen intersections retained in both comparison modes. -/
def localSignedProjection (m : Mode) (diagrams : Bool) :
    LocalSigned.read (signedRecord m diagrams (ℤ × ℤ)) ⟶
      LocalSigned.read (signedRecord m diagrams ℤ) :=
  LocalSigned.homEquiv _ _ (signedProjection m diagrams)

/-- Formula (22.2) recovers every component of the signed projection,
including both context maps and the noninjective coefficient map. -/
theorem signedProjection_recovered (m : Mode) (diagrams : Bool) :
    (LocalSigned.homEquiv (signedRecord m diagrams (ℤ × ℤ))
      (signedRecord m diagrams ℤ)).symm (localSignedProjection m diagrams) =
        signedProjection m diagrams :=
  (LocalSigned.homEquiv _ _).symm_apply_apply _

/-- Reading reflects isomorphisms, so the source collapse in Example 22.2b
also prevents the signed table comparison from being invertible. -/
theorem localSignedProjection_not_iso (m : Mode) (diagrams : Bool) :
    ¬ IsIso (localSignedProjection m diagrams) := by
  intro h
  let e := Cat.equivOfIso (LocalSigned.iso.{0,0} m true diagrams Unit)
  haveI : IsIso (e.functor.map (signedProjection m diagrams)) := h
  exact signed_not_iso m diagrams (isIso_of_reflects_iso (signedProjection m diagrams) e.functor)

/-- The two extensions of the observed invariant in Example 22.2b give
distinct native representatives of the same signed projection class. -/
theorem signed_different_choices (m : Mode) (diagrams : Bool) :
    let N := (SignedRecord.choices.{0,0} m true diagrams Unit).native
    let X := signedRecord m diagrams (ℤ × ℤ)
    let Y := signedRecord m diagrams ℤ
    ∃ a b : N.Representative X Y, a ≠ b ∧
      Quotient.mk (N.same X Y) a = Quotient.mk (N.same X Y) b ∧
      a.1 = signedProjection m diagrams ∧ b.1 = signedProjection m diagrams := by
  intro N X Y
  let present (e : Option Bool ≃ Option Bool) (he : e none = none) : N.Representative X Y :=
    ⟨signedProjection m diagrams, ⟨⟨fun _ => e, fun _ _ => he⟩⟩⟩
  obtain ⟨e, f, h, k⟩ := LawMap.Witness.choices_differ
  refine ⟨present e (k ()).1, present f (k ()).2, ?_, (N.equal_iff _ _).mpr rfl, rfl, rfl⟩
  intro p
  apply h
  exact congrArg (fun a : N.Representative X Y =>
    (show Option Bool ≃ Option Bool from a.2.down.identify ())) p

/-- Even after forgetting the auxiliary choice, the class of the signed
projection is a noninvertible local morphism. -/
theorem signedProjection_after_quotient (m : Mode) (diagrams : Bool) :
    ¬ IsIso ((SignedRecord.choices.{0,0} m true diagrams Unit).classEquiv
      (SignedRecord.presentation m true diagrams Unit) _ _ (signedProjection m diagrams)) :=
  fun h => signed_not_iso m diagrams
    (((SignedRecord.choices.{0,0} m true diagrams Unit).class_isIso_iff
      (SignedRecord.presentation m true diagrams Unit) _ _ (signedProjection m diagrams)).mp h)

/-- The class is still not invertible if the primitive action queries must
be supplied at every possible pair of target names. -/
theorem actionProjection_after_quotient (diagrams : Bool) :
    ¬ IsIso ((SignedRecord.choices.{0,0} .explicit true diagrams Unit).classEquiv
      (SignedRecord.actionPresentation true diagrams Unit) _ _
        (signedProjection .explicit diagrams)) :=
  fun h => signed_not_iso .explicit diagrams
    (((SignedRecord.choices.{0,0} .explicit true diagrams Unit).class_isIso_iff
      (SignedRecord.actionPresentation true diagrams Unit) _ _
        (signedProjection .explicit diagrams)).mp h)

end Examples

end SHIGURE.Reconstruction.Geometry
