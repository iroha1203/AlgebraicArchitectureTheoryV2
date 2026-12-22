import Formal.SHIGURE.Part7.LocalReconstruction.RepairExactProjection
import Formal.SHIGURE.Part7.LocalReconstruction.RepairRecorded

/-! # Native solutions with arbitrary recorded origins (Theorem 22.5)

## Implementation notes

Keep all vertex coordinates through the two native pullbacks. Projecting
to the actual operation tables produces the triples of Proposition 11.5a.
Returning their original half gives the same functor as evaluation at
zero. The comparison to the displayed half uses the coordinate change
at both ends. Permission inclusions preserve all three components.
-/

noncomputable section

universe u v w t i j m n s r

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T : Set L.Candidate}

open ActionRule ActionData
attribute [local instance] ActionRule.output

variable (H L S)

/-- Keep the full table of origins for general identifications of the displayed diagram. -/
abbrev Marked := Local H L S (J := R.A) (Equiv.refl R.C0)

/-- The actual triples with their two comparisons are recovered from the
native endpoint and evaluation fibers. -/
def moved : Marked H L S ≌ Moved H L S :=
  (tableEquivalence H L S (J := R.A) (Equiv.refl R.C0)).trans
    (Table.movedEquivalence H L S)

/-- Recovering the original repair of the triple reads the graph at zero. -/
theorem moved_original :
    (moved H L S).functor ⋙ originalFunctor H L S =
      physical H L S (J := R.A) (Equiv.refl R.C0) := rfl

/-- Starting in the conditional family, the native reading followed by
reconstruction gives the actual functor to triples of Proposition 11.5a. -/
theorem moved_solutions :
    (solutions H L S (J := R.A) (Equiv.refl R.C0)).functor ⋙ (moved H L S).functor =
      Carried.triples H L S := by
  change ((solutions H L S (J := R.A) (Equiv.refl R.C0)).functor ⋙
    project H L S (J := R.A) (Equiv.refl R.C0)) ⋙
    Table.toFamily (J := R.A) (Equiv.refl R.C0) H L S ⋙ Carried.triples H L S = _
  rw [project_solutions, ← Functor.assoc, Table.fromFamily_toFamily, Functor.id_comp]

/-- In the strict chart the same comparison needs only the one trivial label. -/
def strict : Local H L S Table.strictChart ≌ Repair H L S :=
  physicalEquivalence H L S Table.strictChart ()

variable {L S}

/-- The larger permission set retains the whole displayed triple and
both components of each comparison, even when the source is empty. -/
theorem enlarge_moved (i : S ⊆ T) :
    enlarge H (J := R.A) (Equiv.refl R.C0) i ⋙ (moved H L T).functor =
      (moved H L S).functor ⋙ Table.enlargeMoved H i := by
  change (enlarge H (J := R.A) (Equiv.refl R.C0) i ⋙
    project H L T (J := R.A) (Equiv.refl R.C0)) ⋙ (Table.movedEquivalence H L T).functor = _
  rw [enlarge_project, Functor.assoc, Table.enlarge_moved]
  rfl

variable {H}

/-- The displayed operation is the chosen reference followed by the action
of the transported correction. -/
theorem moved_edge (A : Marked H L S) (e : Edge V) :
    ((moved H L S).functor.obj A).shownDiagram.data.op e =
      R.base e ≫ R.act ((Table.displayed A.fst.fst).apply e 0) :=
  Table.moved_edge A.fst.fst e

/-- On a pinned vertex the component of the identification is the inverse shift. -/
theorem moved_fixed (A : Marked H L S) (h : L.P.Fixed H) (x : L.P.Point) :
    (((moved H L S).functor.obj A).identification h).hom.app (Shape.vertex L.P.skeleton x) =
      R.act (-A.fst.fst.tags.value x.val) :=
  Table.moved_fixed A.fst.fst h x

/-- The original and displayed comparisons use their two actual origin values. -/
theorem moved_hom {A B : Marked H L S} (f : A ⟶ B) (x : V) :
    ((moved H L S).functor.map f).beta.app x = R.vertical (f.fst.fst.graph.apply x 0) ∧
      ((moved H L S).functor.map f).gamma.hom.app (Shape.vertex K x) =
        R.act ((Table.gamma f.fst.fst).apply x 0) :=
  Table.moved_hom f.fst.fst x

end SHIGURE.Reconstruction.RepairRule.Native
