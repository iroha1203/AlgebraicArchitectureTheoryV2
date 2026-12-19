import Formal.SHIGURE.Part5.Transport.CompatibilitySwapModel
import Formal.SHIGURE.Part5.Transport.CompatibilityRowChange
import Formal.SHIGURE.Part5.Transport.CompatibilityIterated

/-!
# 構成14.10c　交換で移る sort を保持する条件

## Implementation notes

同じ sort を両側で削ると支持を失う。固定先の交換に従って残せば支持があり、係数変更を施せる。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open Reduct.Lines PolynomialSupportedTerminals.OmittedLawQuotient
namespace Swap
/-- 一つの sort のみを残す文脈。 -/
def one (s : Bool) : DeclarationContext pres where
  declarations := {Declaration.sort s}
  closed := by
    intro a h
    change a = Declaration.sort s at h
    subst a
    exact Set.empty_subset _

/-- sort の選び方が全ての翻訳に沿えば、指定した代表と導出は閉じている。 -/
theorem closed_of_sorts (M : ∀ i, DeclarationContext (family.presentation i))
    (h : ∀ {i j : Index}, (i ⟶ j) → ∀ s : Bool, Declaration.sort s ∈ (M i).declarations →
      Declaration.sort (flipAt j (flipAt i s)) ∈ (M j).declarations) :
    family.Closed M where
  representative f := {
    sorts := h f
    operations op := by cases op with
      | total f => exact nomatch f
      | quantity q => exact nomatch q
      | partialOp p => exact nomatch p
    relations r := nomatch r
    domains p := nomatch p
    total f := nomatch f
    quantity q := nomatch q
    partialDefined p := nomatch p
    definedPartial p := nomatch p
    preserves l := nomatch l.val }
  unit _ := {
    operation op := by cases op with
      | total f => exact nomatch f
      | quantity q => exact nomatch q
      | partialOp p => exact nomatch p
    relation r := nomatch r
    partialDomain p := nomatch p }
  composition _ _ := {
    operation op := by cases op with
      | total f => exact nomatch f
      | quantity q => exact nomatch q
      | partialOp p => exact nomatch p
    relation r := nomatch r
    partialDomain p := nomatch p }
  identificationLeft e := nomatch e
  identificationRight e := nomatch e
  identification e := nomatch e

/-- 同定の像を含む一つの sort を残せる。 -/
def kept : family.ClosedContextFamily :=
  ⟨fun i => one (flipAt i true), closed_of_sorts _ (by
    intro i j _ s hs
    change Declaration.sort s = Declaration.sort (P := pres) (flipAt i true) at hs
    cases hs
    rw [flip_twice]
    rfl)⟩

/-- 両側で同じ sort を機械的に選ぶと交換に対して閉じない。 -/
theorem missing : ¬ family.Closed (fun _ => one true) := by
  intro h
  have dropped := (h.representative (bridge (Discrete.mk true)).hom).sorts true rfl
  change Declaration.sort false = Declaration.sort (P := pres) true at dropped
  cases dropped

/-- 整数から二元体に移しても、同定を含む図式を交換に沿って制限できる。 -/
theorem changed :
    changeRing (Int.castRingHom (ZMod 2)) (cut family kept sample) =
      cut family kept (changeRing (Int.castRingHom (ZMod 2)) sample) :=
  cut_change family (Int.castRingHom (ZMod 2)) kept sample

end Swap
end SHIGURE.Transport.Constraint.Compatibility.Supported
