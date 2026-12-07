import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedComparisonTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedContextCell

/-! # Shared carrier identities under supported native context restriction -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory DeclarationContext
open CopyingTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}}

/-- The supported declaration functor preserves the carriers retained by the
actual context inclusion. Its native interchange is an equality cell. -/
theorem contextTotal_fixesShared {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R : Scheme.{u}ᵒᵖ}
    (small : SharedNames D U K) (large : SharedNames D V K)
    (kept : ∀ i : J, LiteralSharedSyntax (SetTheory.contextInterpretation (inside i)) (small i) (large i))
    {A B : TotalCategory (D.copyingModels V R).toPseudoFunctor'} {f : A ⟶ B}
    (hf : FixesShared D large f) :
    FixesShared D small ((D.copyingContextModelRestriction inside R).map f) := by
  let G := (D.copyingModels U R).toPseudoFunctor'
  let P (i : J) {M N : G.obj ⟨op i⟩} (g : M ⟶ N) : Prop :=
    HasSharedIdentity (small i) g
  have append (i : J) {M N L : G.obj ⟨op i⟩} (g : M ⟶ N) (e : N = L)
      (hg : P i g) : P i (g ≫ eqToHom e) :=
    HasSharedIdentity.comp hg (HasSharedIdentity.of_model_eq e)
  have native := HasSharedIdentity.of_functor_eq (contextChange_pointPullback D inside R A.base)
    (g := f.fiber) (HasSharedIdentity.interpretation (kept A.base).sorts
      (show HasSharedIdentity (large A.base) f.fiber from hf))
  exact strictTotalMap_preservesFiber (D.copyingContextChange inside R) P append f
    (contextChange_square D inside R f.base) (contextChange_naturality_eqTransport D inside R f.base)
    native

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
