import Formal.SHIGURE.Part4.Ariadne.FiberTransferData

/-! # Coordinates of the comparison with a named defect -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}

variable (F : C ⟶ D) (δ : C.X 2) (ε : D.X 2) (e : F.f 2 δ = ε)
  (P : A ⥤ B) (U : A ⥤ Object C δ) (V : B ⥤ Object D ε)
  (s : P ⋙ V = U ⋙ compareTo F δ ε e)
  (b : Function.Bijective U.obj) (a : U.IsEquivalence) (c : V.IsEquivalence)

/-- Identifying the image defect leaves the source functor unchanged. -/
theorem reading_source :
    (reading F δ ε e P U V s b a c).source = U := by
  subst ε
  rfl

/-- The specified repair still has its original target coordinate. -/
theorem reading_target (k : B) :
    ((reading F δ ε e P U V s b a c).target.obj k).value = (V.obj k).value := by
  subst ε
  rfl

/-- The target isomorphism retains its original label. -/
theorem reading_label {k k' : B} (f : k ⟶ k') :
    ((reading F δ ε e P U V s b a c).target.map f).label = (V.map f).label := by
  subst ε
  rfl

variable {P F δ}

/-- The triangle uses that same label because the comparison square is strict. -/
theorem Reading.identification (R : Reading P F δ) (k : B) (x : EndpointFiber P k) :
    ((R.transfer k).obj x).iso.hom.label = (R.target.map x.iso.hom).label := by
  change ((eqToIso R.comm.symm).hom.app x.fst ≫ R.target.map x.iso.hom).label = _
  rw [Move.comp_label, eqToIso.hom, eqToHom_app, Move.eq_label, zero_add]

end SHIGURE.Ariadne.Recovery
