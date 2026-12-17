import Formal.SHIGURE.Part4.Ariadne.CompareRealData

/-! # Reidentifications and the degree-zero action in Theorem 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory Quiver
universe u v w t i j m n s r l
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {X : V → E} {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {H : Frame K R}
variable (L : Layout K) (S : Set L.Candidate) (e : L.P.Fixed H)

variable (a b : Solution H L S)

/-- Native translation of the correction is the actual scoped vertex equation. -/
theorem translation_iff (c : L.C0 R S) :
    (actualObjects L S e b).value = (actualObjects L S e a).value +
      (L.scopedComplex H S).d 0 1 (ULift.up c) ↔ b.h = a.h + L.d0 R S c := by
  rw [show (L.scopedComplex H S).d 0 1 = L.maps R S 0 from L.scoped_d H S 0]
  exact (ULift.up.injEq _ _).to_iff

/-- The original degree-zero cochain labels all arrows, with a strict inverse. -/
def actualArrows : (a ⟶ b) ≃ (actualObjects L S e a ⟶ actualObjects L S e b) where
  toFun f := ⟨ULift.up f.b, (translation_iff L S e a b f.b).mpr f.target⟩
  invFun f := ⟨f.label.down, (translation_iff L S e a b f.label.down).mp f.target⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cochain model is functorial on the entire solution groupoid. -/
def readSolutions : Solution H L S ⥤ Object (L.scopedComplex H S) (actualDefect L S e) where
  obj := actualObjects L S e
  map {a b} := actualArrows L S e a b
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison on actual repairs uses exactly the functor in Theorem 11.5. -/
def readRepairs : Repair H L S ⥤ Object (L.scopedComplex H S) (actualDefect L S e) :=
  solveFunctor H L S ⋙ readSolutions L S e

/-- All objects are recovered, without selecting an isomorphic replacement. -/
theorem read_bijective : Function.Bijective (readRepairs L S e).obj :=
  ((repairEquiv H L S).trans (actualObjects L S e)).bijective

/-- All reidentifications are recovered with the specified endpoints. -/
theorem read_map_bijective (a b : Repair H L S) :
    Function.Bijective ((readRepairs L S e).map (X := a) (Y := b)) :=
  ((reidentEquiv a b).trans (actualArrows L S e a.solve b.solve)).bijective

/-- Equivalence with the groupoid to which Theorems 11.21 and 11.22 apply. -/
theorem read_equivalence : (readRepairs L S e).IsEquivalence where
  full := ⟨fun {a b} => (read_map_bijective L S e a b).2⟩
  faithful := ⟨fun {a b} => (read_map_bijective L S e a b).1⟩
  essSurj := ⟨fun b => by
    obtain ⟨a,ha⟩ := (read_bijective L S e).2 b
    exact ⟨a,⟨eqToIso ha⟩⟩⟩

end SHIGURE.Ariadne.Recovery
