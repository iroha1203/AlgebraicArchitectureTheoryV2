import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # Unrestricted replacement over a shared groupoid in Theorem 11.9

## Implementation notes

Use the same categorical pullback as in Theorem 11.6. Only the first
leg changes. The given natural isomorphism therefore composes on the
source side of the matching isomorphism, even for an unchanged first
functor. No equality of shared objects is required.
-/

noncomputable section
namespace SHIGURE.Ariadne.Replace
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} (F : I ≌ I') (α : F.functor ⋙ β' ≅ β) (γ : J ⥤ B)

/-- Theorem 11.9. Apply the internal equivalence while holding the
external groupoid and its entire projection fixed. -/
def forward (α : F.functor ⋙ β' ≅ β) :
    CategoricalPullback β γ ⥤ CategoricalPullback β' γ :=
  ConstrainedChanges.pullbackMap F.functor (𝟭 _) (𝟭 _) α (Iso.refl _)

/-- The internal entry is the given image. -/
theorem internal (x : CategoricalPullback β γ) :
    ((forward F γ α).obj x).fst = F.functor.obj x.fst := rfl

/-- The external entry is unchanged. -/
theorem external (x : CategoricalPullback β γ) :
    ((forward F γ α).obj x).snd = x.snd := rfl

/-- The specified comparison is composed with the original gluing
isomorphism, with its direction as in Theorem 11.9. -/
theorem matching (x : CategoricalPullback β γ) :
    ((forward F γ α).obj x).iso = α.app x.fst ≪≫ x.iso := by
  apply Iso.ext
  simp [forward, ConstrainedChanges.pullbackMap]

end SHIGURE.Ariadne.Replace
