import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Detecting the low-degree quasi-isomorphism (C.1)

At degree one the target has no incoming differential. The middle map
of the comparison identifies its middle term with the cokernel of the
source differential. Injectivity on the next term then suffices.
-/

namespace SHIGURE.Cotangent
open CategoryTheory CategoryTheory.Limits
variable {C : Type*} [Category* C] [Abelian C] {S T : ShortComplex C}

/-- The middle comparison is the actual cokernel projection when the
source image equals its kernel and it is epic. -/
theorem quasiIso_of_cokernel (φ : S ⟶ T) (ht : T.f = 0)
    (h : S.f ≫ φ.τ₂ = 0) (hex : (ShortComplex.mk S.f φ.τ₂ h).Exact)
    (he : Epi φ.τ₂) (hm : Mono φ.τ₃) : ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff]
  refine ShortComplex.isIso_homologyMap_of_isIso_opcyclesMap_of_mono ?_ hm
  haveI : Epi (ShortComplex.mk S.f φ.τ₂ h).g := he
  haveI := T.isIso_pOpcycles ht
  let e := S.isoOpcyclesOfIsColimit (cc := CokernelCofork.ofπ φ.τ₂ h) hex.gIsCokernel
  have hπ : S.pOpcycles ≫ e.inv = φ.τ₂ :=
    S.pOpcycles_π_isoOpcyclesOfIsColimit_inv _
  have eq : ShortComplex.opcyclesMap φ = e.inv ≫ T.pOpcycles := by
    rw [← cancel_epi S.pOpcycles, ShortComplex.p_opcyclesMap, ← Category.assoc, hπ]
  rw [eq]
  infer_instance

end SHIGURE.Cotangent
