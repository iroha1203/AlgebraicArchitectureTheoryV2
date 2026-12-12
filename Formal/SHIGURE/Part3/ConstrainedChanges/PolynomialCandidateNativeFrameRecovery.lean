import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameAction
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery

/-! # Recovering the GL between labelled frames

## Implementation notes

A native comparison is invertible in the original state fiber.
Apply the carrier functor there to avoid choosing a representative
of a theory arrow when acting on a frame.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges RealizationFamilies.Quotient

variable {X : Scheme.{u}} {n : ℕ} {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}

local notation "L" => Marked.freeModuleSheaf X n
local notation "E" => freeSheafAutomorphismMulEquiv X n

/-- Theorem 8.6 transports a genuine basis through every native
isomorphism, including comparisons changing the theory. -/
theorem map_frame_isIso (f : A ≅ B) (p : Points L A) (hp : IsIso p.2) :
    IsIso (map L f.hom p).2 := by
  have state : IsIso (f.hom.fiber.onSort p.1) := by
    let F := LocallyFreePolynomialModels.carrier (X := X) (T := A.base.obj) p.1
    let e := (TotalEndpointIso.ofIso f).stateIso
    have eqn : F.map e.hom = f.hom.fiber.onSort p.1 :=
      congrArg F.map (TotalEndpointIso.ofIso_stateIso_hom f)
    rw [← eqn]
    exact Iso.isIso_hom (F.mapIso e)
  change IsIso ((p.2 ≫ f.hom.fiber.onSort p.1) ≫ eqToHom (pullback_carrier f.hom.base B.fiber p.1))
  infer_instance

/-- Two actual frames of the same labelled sort of Definition 8.5
determine a unique GL acting between them. -/
theorem frameAction_existsUnique (p t : Points L A) (hp : IsIso p.2) (ht : IsIso t.2)
    (hs : p.1 = t.1) :
    ∃! G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤), p = frameAction t G := by
  rcases p with ⟨s, p⟩
  rcases t with ⟨r, t⟩
  change s = r at hs
  subst r
  change IsIso p at hp
  change IsIso t at ht
  let g := asIso p ≪≫ (asIso t).symm
  have acts : (⟨s, p⟩ : Points L A) = frameAction ⟨s, t⟩ ((E) g) := by
    simp only [frameAction, MulEquiv.symm_apply_apply, g, Iso.trans_hom, Iso.symm_hom,
      asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨_, acts, fun _ h => frameAction_injective ⟨s, t⟩ ht (h.symm.trans acts)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
