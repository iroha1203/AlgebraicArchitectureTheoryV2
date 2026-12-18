import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionActual
import Formal.SHIGURE.Part4.Ariadne.PatchMaps

/-! # Retaining the vertex identifications of Theorem 11.5 in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) {H : Frame K R} (L : Layout K)

variable {A B : Repair H L Set.univ}

/-- Reidentifications are retained as actual vertex automorphisms.
The equation asks only for agreement between neighbors. -/
def Arrows (A B : Repair H L Set.univ) :=
  {f : ∀ i, LocalRepair.ofGlobal A (c.part i) ⟶ LocalRepair.ofGlobal B (c.part i) //
    ∀ i (x : (c.part i).vertices),
      (f i).app x = (f (i+1)).app ⟨x.val,(c.inc (Nat.le_succ i)).1 x.property⟩}

/-- Any two stages sharing a vertex read the same automorphism. -/
theorem later_app (f : Arrows c L A B) {a b : ℕ} (h : a ≤ b)
    (x : (c.part a).vertices) :
    (f.val a).app x = (f.val b).app ⟨x.val,(c.inc h).1 x.property⟩ := by
  induction h with
  | refl => rfl
  | @step j h ih => exact ih.trans (f.property j _)

/-- Read a reidentification along the entire tower. -/
def restrictArrow (g : A ⟶ B) : Arrows c L A B :=
  ⟨fun i => Patch.projectHom (c.part i) g,fun _ _ => rfl⟩

/-- Every compatible family is realized by exactly one actual
reidentification of the original repairs. -/
theorem exists_arrow (f : Arrows c L A B) :
    ∃! g : A ⟶ B, restrictArrow c L g = f := by
  have e := Patch.existsUnique_projectHom c.part c.covers f.val
    (fun a b x => (later_app c L f (le_max_left a b) ⟨x.val,x.property.1⟩).trans
      (later_app c L f (le_max_right a b) ⟨x.val,x.property.2⟩).symm)
  obtain ⟨g,t,u⟩ := e
  exact ⟨g,Subtype.ext (funext t),fun _ h =>
    u _ (fun i => congrFun (congrArg Subtype.val h) i)⟩

end SHIGURE.Exhaustion
