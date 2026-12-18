import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSequence

/-! # Sectionwise kernels and locally surjective projections -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {N E Q : Sheaf J Ab.{max u v}} (i : N ⟶ E) (p : E ⟶ Q)
namespace Sequence
variable (inj : ∀ X, Function.Injective (i.val.app X))
  (im : ∀ X (x : E.val.obj X), p.val.app X x = 0 ↔ ∃ y, i.val.app X y = x)

/-- The complex of sheaves with these two given morphisms. -/
def complex (e : ∀ X (x : E.val.obj X), p.val.app X x = 0 ↔ ∃ y, i.val.app X y = x) :
    ShortComplex (Sheaf J Ab.{max u v}) :=
  ShortComplex.mk i p (zero i p e)

include inj im in
/-- For (12.6), exactness on the left is checked on sections, while surjectivity on
the right is only needed locally. -/
theorem short (sur : Presheaf.IsLocallySurjective J p.val) :
    (complex i p im).ShortExact := by
  haveI : Mono i := mono i inj
  haveI : Sheaf.IsLocallySurjective p := sur
  refine ShortComplex.ShortExact.mk' ?_ (show Mono i from inferInstance)
    (show Epi p from inferInstance)
  apply ShortComplex.exact_of_f_is_kernel
  exact KernelFork.IsLimit.ofι' i (zero i p im) fun a ha =>
    Classical.indefiniteDescription _ (factor i p inj im a ha)

end Sequence

end SHIGURE.Conormal
