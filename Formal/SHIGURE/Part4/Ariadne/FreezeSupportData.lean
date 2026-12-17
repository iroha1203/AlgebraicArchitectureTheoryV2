import Formal.SHIGURE.Part4.Ariadne.FreezeInputData

/-! # Coordinate projections for the frozen support in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- Retain any specified edge coordinates, extending them by zero
on the remaining edges of the original presentation. -/
def retain (T : Set L.Candidate) (W : Set (Edge V)) : L.C1 R T →+ L.C1 R T := by
  classical
  refine AddMonoidHom.mk' (fun x => ⟨(fun e => if e ∈ W then x.val e else 0), ?_, ?_⟩) ?_
  · change L.P.cut1 R _ = 0
    funext e
    change (if e.val ∈ W then x.val e.val else 0) = 0
    have h : x.val e.val = 0 := congrFun (show L.P.cut1 R x.val = 0 from x.property.1) e
    simp [h]
  · intro e he
    simp [x.property.2 e he]
  · intro x y
    apply Subtype.ext
    funext e
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    split <;> simp

open scoped Classical in
/-- Evaluate the projection on any edge in the original coordinates. -/
theorem retain_apply (W : Set (Edge V)) (x : L.C1 R T) (e : Edge V) :
    (retain L R T W x).val e = if e ∈ W then x.val e else 0 := rfl

/-- Exactly the named edges released by going from S to T. -/
def frozen (S T : Set L.Candidate) : Set (Edge V) :=
  Subtype.val '' (T \ S)

/-- Test the frozen set at a named candidate. -/
theorem mem_frozen (e : L.Candidate) :
    e.val ∈ frozen L S T ↔ e ∈ T ∧ e ∉ S :=
  by
    constructor
    · rintro ⟨f,hf,h⟩
      exact Subtype.val_injective h ▸ hf
    · exact fun h => ⟨e,h,rfl⟩

/-- The map retaining the frozen coordinates is a projection. -/
theorem retain_twice (W : Set (Edge V)) (x : L.C1 R T) :
    retain L R T W (retain L R T W x) = retain L R T W x := by
  apply Subtype.ext
  funext e
  by_cases he : e ∈ W <;> simp [retain_apply, he]

end SHIGURE.Ariadne.Freeze
