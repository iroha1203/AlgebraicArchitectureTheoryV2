import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCarrierTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily
import Mathlib.Logic.Function.Basic

/-! # Replacing original sheaf carriers along a named inclusion -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

section DependentFamily

variable {I J C : Type*}

/-- A dependent family of isomorphisms respects a change of its index, including
all the equality transports into the supplied carrier. -/
private theorem reindexCarrierIso [Category* C] {f : I → J} {A : J → C} {B : I → C}
    (isos : ∀ i, A (f i) ≅ B i) {a b : I} (same : a = b) (hf : f a = f b)
    {Q : C} (qa : Q = B a) (qb : Q = B b) :
    (eqToIso (congrArg A hf.symm) ≪≫ isos a ≪≫ (eqToIso qa).symm) ≪≫ eqToIso qb = isos b := by
  cases same
  have hfRefl : hf = rfl := Subsingleton.elim _ _
  cases hfRefl
  have equal : qb = qa := Subsingleton.elim _ _
  cases equal
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- Extend the supplied new carriers on an included family by the old carriers elsewhere. -/
def replacementCarriers (f : I → J) (A : J → C) (B : I → C) : J → C :=
  Function.extend f B A

/-- The included indices have exactly the prescribed carriers after replacement. -/
theorem replacementCarriers_named (f : I → J) (hf : Function.Injective f)
    (A : J → C) (B : I → C) (i : I) :
    replacementCarriers f A B (f i) = B i :=
  hf.extend_apply B A i

variable [Category* C]

/-- The supplied isomorphisms on the image and the identity at every other carrier. -/
def replacementCarrierIso (f : I → J) (A : J → C) (B : I → C)
    (e : ∀ i, A (f i) ≅ B i) (j : J) : A j ≅ replacementCarriers f A B j := by
  classical
  by_cases h : ∃ i, f i = j
  · let i := Classical.choose h
    have hi : f i = j := Classical.choose_spec h
    have carrier : replacementCarriers f A B j = B i := by
      unfold replacementCarriers Function.extend
      rw [dif_pos h]
    exact eqToIso (congrArg A hi.symm) ≪≫ e i ≪≫ (eqToIso carrier).symm
  · exact (eqToIso (Function.extend_apply' B A j h)).symm

/-- The extended carrier comparison is the given comparison on each named carrier. -/
theorem replacementCarrierIso_named (f : I → J) (hf : Function.Injective f)
    (A : J → C) (B : I → C) (e : ∀ i, A (f i) ≅ B i) (i : I) :
    replacementCarrierIso f A B e (f i) ≪≫ eqToIso (replacementCarriers_named f hf A B i) = e i := by
  classical
  unfold replacementCarrierIso
  split_ifs with h
  · have chosen : Classical.choose h = i := hf (Classical.choose_spec h)
    have carrier : replacementCarriers f A B (f i) = B (Classical.choose h) :=
      (congrArg (replacementCarriers f A B) (Classical.choose_spec h)).symm.trans
        (replacementCarriers_named f hf A B (Classical.choose h))
    exact reindexCarrierIso e chosen (Classical.choose_spec h) carrier
      (replacementCarriers_named f hf A B i)
  · exact (h ⟨i, rfl⟩).elim

end DependentFamily

namespace LocallyFreePolynomialModels

variable {X : Scheme.{u}} {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (A : LocallyFreePolynomialModels X T)
  (M : T.signature.SortType → X.Modules) (e : ∀ s, A.str.carrier s ≅ M s)

/-- Conjugate the original independent primitives and transport their rank and Laws. -/
def replaceCarrierModel : LocallyFreePolynomialModels X T :=
  ⟨A.1, A.str.transport M e, (fun s => (A.2.property.1 s).ofIso (e s)),
    (fun W g l => Structure.law_holds_of_iso (A.str.transportTestStructureIso M e W g)
      (A.2.property.2 W g l))⟩

/-- The native module comparisons preserve every original primitive after carrier replacement. -/
def replaceCarrierModelIso : A ≅ replaceCarrierModel A M e :=
  Hom.isoOfCarrierIso
    (⟨(fun s => (e s).hom),
      (fun W g => (A.str.transportTestStructureMap M e W g).total_comm),
      (fun W g => (A.str.transportTestStructureMap M e W g).quantity_comm)⟩ :
      Hom A (replaceCarrierModel A M e))
    e (fun _ => rfl)

end LocallyFreePolynomialModels

end SHIGURE.PolynomialRealizations
