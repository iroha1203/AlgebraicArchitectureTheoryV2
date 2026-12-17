import Formal.SHIGURE.Part4.Ariadne.CompareApplyChange
import Formal.SHIGURE.Part4.Ariadne.FiberActualData
import Formal.SHIGURE.Part4.Ariadne.FiberSquareEquivalence

/-! # The square identifying a repair comparison with a cochain map -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}

/-- Coordinate functors for a comparison. The source is read bijectively
on objects. The target only needs to recover the isomorphisms between its
specified objects. -/
structure Reading (P : A ⥤ B) (F : C ⟶ D) (δ : C.X 2) where
  /-- Read each source repair with all its arrows. -/
  source : A ⥤ Object C δ
  /-- Read the target at the actual image defect. -/
  target : B ⥤ Object D (F.f 2 δ)
  /-- The strict comparison square. -/
  comm : P ⋙ target = source ⋙ compare F δ
  /-- Every correction describes exactly one source repair. -/
  bij : Function.Bijective source.obj
  /-- Lift and reflect reidentifications at the source. -/
  left : source.IsEquivalence
  /-- Lift and reflect reidentifications at the target. -/
  right : target.FullyFaithful

/-- Identify the defect once, allowing both native and raised comparisons. -/
def reading (F : C ⟶ D) (δ : C.X 2) (ε : D.X 2) (e : F.f 2 δ = ε)
    (P : A ⥤ B) (U : A ⥤ Object C δ) (V : B ⥤ Object D ε)
    (s : P ⋙ V = U ⋙ compareTo F δ ε e)
    (b : Function.Bijective U.obj) (a : U.IsEquivalence) (c : V.IsEquivalence) :
    Reading P F δ := by
  subst ε
  exact ⟨U,V,s,b,a,Functor.FullyFaithful.ofFullyFaithful V⟩

variable (R : Reading P F δ) (k : B)

/-- The comparison on the fiber retains its isomorphism to the given target. -/
def Reading.transfer : EndpointFiber P k ⥤ Fiber F (R.target.obj k) :=
  Endpoint.transport R.source R.target (eqToIso R.comm.symm) k

/-- Transport of the whole fiber is bijective on objects. -/
theorem Reading.bijective : Function.Bijective (R.transfer k).obj := by
  letI := R.right.full
  letI := R.right.faithful
  exact Endpoint.object_bijective R.source R.target (eqToIso R.comm.symm) k R.bij

/-- Transport also retains every arrow of the specified fiber. -/
theorem Reading.equivalence : (R.transfer k).IsEquivalence := by
  letI := R.left
  letI := R.right.full
  letI := R.right.faithful
  exact Endpoint.equivalence R.source R.target (eqToIso R.comm.symm) k R.bij

end SHIGURE.Ariadne.Recovery
