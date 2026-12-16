import Formal.SHIGURE.Part4.Ariadne.ActionLawObjects
import Formal.SHIGURE.Part4.Ariadne.ActionLawSquare
import Formal.SHIGURE.Part4.Ariadne.RepairTranslation

/-! # All comparisons of admissible regular models in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace RegularMap
open ActionData
variable {op op' : ActiveOps R.A} (a : Allowed H L S op) (a' : Allowed H L S op')

/-- Since both actual edge functions pass the pinning test, a comparison
preserving marked origins already lies in the scoped group (11.4). -/
theorem offset_mem (f : RegularMap R op op') (b : f.Pointed L)
    (ha : Allowed H L S op) (ha' : Allowed H L S op') : f.offset ∈ L.C0 R S :=
  L.mem_C0_of_difference R ⟨f.offset, (f.pointed_iff L).mp b⟩ ha.solution.h ha'.solution.h
    (f.read_eq_add_d0 ha'.equivariant)

/-- In particular the forbidden-edge differential vanishes without imposing it on the maps. -/
theorem forbidden_zero (f : RegularMap R op op') (b : f.Pointed L)
    (ha : Allowed H L S op) (ha' : Allowed H L S op') (e : L.Candidate) (he : e ∉ S) :
    R.d0 f.offset e.val = 0 :=
  ((L.mem_C0 R S _).mp (f.offset_mem b ha ha')).2.2 e he

/-- Read the translation arrow of Theorem 11.5 from the model comparison. -/
def extract (f : {f : RegularMap R op op' // f.Pointed L}) : a.solution ⟶ a'.solution where
  b := ⟨f.val.offset, f.val.offset_mem f.property a a'⟩
  target := Subtype.ext (f.val.read_eq_add_d0 a'.equivariant)

/-- Realize a scoped translation by a comparison preserving all marked origins. -/
def realize (g : a.solution ⟶ a'.solution) : {f : RegularMap R op op' // f.Pointed L} := by
  have h : read R op' = read R op + R.d0 g.b.val := congrArg Subtype.val g.target
  refine ⟨ofEquation a.equivariant a'.equivariant g.b.val h, ?_⟩
  rw [pointed_iff, offset_ofEquation]
  exact g.b.property.1

/-- Reading the origins of the realized comparison gives the exact original parameter. -/
theorem realize_offset (g : a.solution ⟶ a'.solution) :
    (realize a a' g).val.offset = g.b.val :=
  offset_ofEquation a.equivariant a'.equivariant g.b.val (congrArg Subtype.val g.target)

/-- The actual functions and every translation parameter determine each other. -/
def comparisonEquiv :
    {f : RegularMap R op op' // f.Pointed L} ≃ (a.solution ⟶ a'.solution) where
  toFun := extract a a'
  invFun := realize a a'
  left_inv f := Subtype.ext (offset_injective (realize_offset a a' (extract a a' f)))
  right_inv g := Translation.ext (Subtype.ext (realize_offset a a' g))

end RegularMap
end SHIGURE.Ariadne
