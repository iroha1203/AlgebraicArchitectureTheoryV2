import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryCheck
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryPair

/-! # Preservation requires the domain checks of Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
namespace Test

/-- A complete record of identity images on the Boolean carrier. -/
def ids (b : Bool) (_ : Unit) : Images (model b) (Set.univ : Set (State (model true))) :=
  fun k _ => k.2

/-- The sheet determines the output and the entire one-place tuple. -/
theorem recorded :
    showsValue (ids true ()) (s := ()) true true ∧
    showsTuple (ids true ()) (Γ := [()]) (.cons true .empty) (.cons true .empty) :=
  ⟨⟨trivial,rfl⟩,fun _ _ => ⟨trivial,rfl⟩⟩

/-- Neither the output nor the tuple can be silently replaced. -/
theorem changed :
    ¬ showsValue (ids true ()) (s := ()) true false ∧
    ¬ showsTuple (ids true ()) (Γ := [()]) (.cons true .empty) (.cons false .empty) := by
  constructor
  · rintro ⟨_,h⟩
    exact Bool.false_ne_true h.symm
  · intro h
    obtain ⟨_,e⟩ := h () .here
    exact Bool.false_ne_true e.symm

/-- Keeping the partial domain passes both preservation tests. -/
theorem valid : Checks (ids true) where
  total _ x := ⟨(),x,fun _ _ => ⟨trivial,rfl⟩,trivial,rfl⟩
  relation r := Empty.elim r
  quantity q := Empty.elim q
  partialOp _ x := ⟨(),x,fun _ _ => ⟨trivial,rfl⟩,trivial,rfl⟩

/-- Merely changing the target domain loses the same map. -/
theorem invalid : ¬ Checks (ids false) := by
  intro h
  obtain ⟨i,y,hy,_⟩ := h.partialOp () ⟨.cons true .empty,rfl⟩
  obtain ⟨_,a⟩ := hy () .here
  have b : y.val.head = false := y.property
  have t : true = y.val.head := a
  exact Bool.false_ne_true (b.symm.trans t.symm)

end Test

end SHIGURE.Queries
