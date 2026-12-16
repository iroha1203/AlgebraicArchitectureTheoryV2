import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverEquivalence

/-! # The relative sheaf comparison on the coefficient axis of Theorem 10.6

## Implementation notes

Use the comparison of Theorem 10.3 itself. In particular its transition
identifies the two restrictions at the level of all sections on common
lifted tests. This characterization requires no choice of local constant
frames for the original sheaves.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Copying Opposite
universe u
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) (sig : Signature.{u})

/-- Restrict to all members and keep the overlap comparisons of Theorem 10.3. -/
def compare : Fiber sig S ⥤ (valid C sig).FullSubcategory :=
  comparison C sig ⋙ encode C sig

/-- Every structure and its primitive fields restrict to the actual chart. -/
theorem compare_obj (A : Fiber sig S) (i : C.I₀) :
    ((compare C sig).obj A).obj.obj i = restrictStructure (C.f i) A := rfl

/-- All maps are carried by restriction to the chart. -/
theorem compare_map {A B : Fiber sig S} (g : A ⟶ B) (i : C.I₀) :
    ((compare C sig).map g).hom.app i = restrictStructureMap (C.f i) g := rfl

/-- The transition compares the two restrictions of a section of the original sheaf. -/
theorem compare_apply (A : Fiber sig S) (s : sig.SortType)
    {i j : C.I₀} {T : Over S} (a : CoverLift C i T) (b : CoverLift C j T)
    (x : (A.carrier s).val.obj (op T)) :
    ((charts ((compare C sig).obj A).obj).carrierCharts s).transitionAt a b
      ((A.carrier s).val.map a.toBase.hom.op x) = (A.carrier s).val.map b.toBase.hom.op x :=
  canonical_apply C A s a b x

/-- The entire coefficient comparison, without a splitting hypothesis. -/
theorem compare_isEquivalence : (compare C sig).IsEquivalence := by
  letI := encode_isEquivalence C sig
  change (comparison C sig ⋙ encode C sig).IsEquivalence
  infer_instance

/-- Full faithfulness on an overlap still holds before imposing the tests there. -/
theorem compare_fullyFaithful :
    (compare C sig ⋙ (valid C sig).ι).Full ∧ (compare C sig ⋙ (valid C sig).ι).Faithful := by
  letI := compare_isEquivalence C sig
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.SheafCover.Nerve
