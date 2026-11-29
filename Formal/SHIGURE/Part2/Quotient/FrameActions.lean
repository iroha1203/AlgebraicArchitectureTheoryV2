import Formal.SHIGURE.Part2.Quotient.FrameChartPoints
import Formal.SHIGURE.Part2.Quotient.SchemePointActions

/-! # Actual pointwise carrier-frame actions

Local free charts glue the scheme representing the carrier-frame sheaf.
The finite native general linear group acts by precomposition of frames.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open CategoryTheory.MonoidalCategory
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- Invertible coefficient matrices act on actual frames by precomposing
their free-coordinate automorphisms. -/
def actFrames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (a : Frames P rank E f)
    (m : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U, ⊤)) : Frames P rank E f :=
  fun s => (freeSheafAutomorphismEquiv U (rank s)).symm (m s) ≪≫ a s

/-- The identity matrices fix every actual carrier frame. -/
theorem actFrames_one {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (a : Frames P rank E f) :
    actFrames P rank E f a 1 = a := by
  funext s
  change (freeSheafAutomorphismMulEquiv U (rank s)).symm 1 ≪≫ a s = a s
  rw [map_one]
  exact Iso.refl_trans _

/-- The right action order is the actual matrix multiplication order. -/
theorem actFrames_mul {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (a : Frames P rank E f)
    (m n : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U, ⊤)) :
    actFrames P rank E f a (m * n) =
      actFrames P rank E f (actFrames P rank E f a m) n := by
  funext s
  change (freeSheafAutomorphismMulEquiv U (rank s)).symm (m s * n s) ≪≫ a s =
    (freeSheafAutomorphismMulEquiv U (rank s)).symm (n s) ≪≫
      (freeSheafAutomorphismMulEquiv U (rank s)).symm (m s) ≪≫ a s
  rw [map_mul]
  exact Iso.trans_assoc _ _ _

/-- Relative to a frame, precomposing by a matrix recovers precisely that matrix. -/
theorem frameCoordinates_actFrames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (a : Frames P rank E f)
    (m : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U, ⊤)) :
    frameCoordinates P rank E f a (actFrames P rank E f a m) = m := by
  funext s
  rw [frameCoordinates_apply]
  change freeSheafAutomorphismEquiv U (rank s)
    (((freeSheafAutomorphismEquiv U (rank s)).symm (m s) ≪≫ a s) ≪≫ (a s).symm) = m s
  rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl, Equiv.apply_symm_apply]

/-- The action on carrier frames commutes with every actual test-scheme pullback. -/
theorem actFrames_pullback {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) {U V : Over T} (g : V ⟶ U)
    (a : Frames P rank E U.hom)
    (m : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U.left, ⊤)) :
    (fun s => pullFrames P rank E U.hom g.left (actFrames P rank E U.hom a m) s ≪≫
      (Scheme.Modules.pullbackCongr (Over.w g)).app (E.obj.carrier s)) =
    actFrames P rank E V.hom
      (fun s => pullFrames P rank E U.hom g.left a s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w g)).app (E.obj.carrier s))
      (fun s => Matrix.GeneralLinearGroup.map g.left.appTop.hom (m s)) := by
  let av : Frames P rank E V.hom := fun s => pullFrames P rank E U.hom g.left a s ≪≫
    (Scheme.Modules.pullbackCongr (Over.w g)).app (E.obj.carrier s)
  apply (frameCoordinates P rank E V.hom av).injective
  funext s
  have h₁ := frameCoordinates_pullback P rank E g (actFrames P rank E U.hom a m) a s
  have h₂ := congrFun (frameCoordinates_actFrames P rank E U.hom a m) s
  have h₃ := congrFun (frameCoordinates_actFrames P rank E V.hom av
    (fun s => Matrix.GeneralLinearGroup.map g.left.appTop.hom (m s))) s
  exact h₁.trans ((congrArg
    (fun z : Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U.left, ⊤) =>
      Matrix.GeneralLinearGroup.map g.left.appTop.hom z) h₂).trans h₃.symm)

/-- The base-changed frame group represents exactly the invertible
matrix families, including their actual group operations. -/
def frameGroupBaseChangePointsMulEquiv [Finite sig.SortType]
    {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (U : Over T) :
    (U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) ≃*
      ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U.left, ⊤) :=
  (groupBaseChangePointsMulEquiv _ b U).trans
    (frameGroupPointsMulEquiv rank (Over.mk (U.hom ≫ b)))

/-- The group-law-preserving frame coordinates commute with every actual test map. -/
theorem frameGroupBaseChangePoints_natural [Finite sig.SortType]
    {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) {U V : Over T} (f : V ⟶ U)
    (g : U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X)
    (s : sig.SortType) :
    frameGroupBaseChangePointsMulEquiv rank b V (f ≫ g) s =
      Matrix.GeneralLinearGroup.map f.left.appTop.hom
        (frameGroupBaseChangePointsMulEquiv rank b U g s) := by
  change frameGroupPoints rank (Over.mk (V.hom ≫ b))
    (groupBaseChangePoints _ b V (f ≫ g)) s = _
  rw [groupBaseChangePoints_natural, frameGroupPoints_natural]
  rfl

end

end SHIGURE.RealizationFamilies.Quotient
