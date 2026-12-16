import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverData

/-! # Local inverses for sheaf descent in Theorem 10.3 -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} {C : Scheme.OpenCover.{u} S} {sig : Signature.{u}}

/-- A sheaf descent morphism is invertible exactly when its chart maps are.
Inverting the horizontal arrows of each overlap square gives the compatibility
of the local inverses as maps of primitive structures. -/
theorem isIso_iff {A B : Data C sig} (f : A ⟶ B) : IsIso f ↔ ∀ i, IsIso (f.app i) := by
  constructor
  · intro hf i
    exact (project (C := C) (sig := sig) i).map_isIso f
  · intro h
    let g : Hom B A := {
      app := fun i => inv (f.app i)
      comm := by
        intro i j
        let left := (restrictStructureFunctor sig (pullback.fst (C.f i) (C.f j))).mapIso
          (asIso (f.app i))
        let right := (restrictStructureFunctor sig (pullback.snd (C.f i) (C.f j))).mapIso
          (asIso (f.app j))
        have sq : CommSq left.hom (A.transition i j).hom (B.transition i j).hom right.hom :=
          ⟨f.comm i j⟩
        exact sq.horiz_inv.w }
    exact ⟨⟨g, hom_ext fun i => IsIso.hom_inv_id (f.app i),
      hom_ext fun i => IsIso.inv_hom_id (f.app i)⟩⟩

end SHIGURE.SheafCover
