import Formal.SHIGURE.Part4.Ariadne.ReplacementPairData

/-! # Gluing reidentifications at arbitrary scope in Corollary 11.25

The permissions constrain the endpoints of an arrow. The fixed vertices
and edge squares of the arrow itself are unchanged when relaxing the scope.
Thus the binary gluing theorem applies to the underlying pullback arrow.
-/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)

/-- Corollary 11.25 API for `project`. The internal restriction retains
the original automorphism at every internal vertex, even before assuming a cover. -/
theorem project_left_app {a b : Repair H L S} (f : a ⟶ b) (x : U.vertices) :
    (StrictPair.left ((project L H S U W).map f)).app x = f.app x.val := rfl

/-- Corollary 11.25 API for `project`. The external restriction retains
the original automorphism at every external vertex, even before assuming a cover. -/
theorem project_right_app {a b : Repair H L S} (f : a ⟶ b) (x : W.vertices) :
    (StrictPair.right ((project L H S U W).map f)).app x = f.app x.val := rfl

/-- Corollary 11.25, arrow gluing. The closed cover includes isolated vertices,
so the two restrictions determine the global reidentification uniquely. -/
theorem arrows (c : Closed.Covers (Mayer.pieces U W)) (a b : Repair H L S) :
    Function.Bijective ((project L H S U W).map (X := a) (Y := b)) := by
  constructor
  · intro f g h
    letI := Binary.split_faithful H L U W c
    have e : (relax L H S).map f = (relax L H S).map g := by
      apply (Binary.split H L U W).map_injective
      exact congrArg (fun k : pair L H S U W a ⟶ pair L H S U W b => k.hom) h
    exact Reident.ext fun x => congrFun (congrArg Reident.app e) x
  · intro f
    letI := Binary.split_full H L U W c
    obtain ⟨g, hg⟩ := (Binary.split H L U W).map_surjective
      (X := (relax L H S).obj a) (Y := (relax L H S).obj b) f.hom
    let d : a ⟶ b := ⟨g.app, g.fixed, g.square⟩
    refine ⟨d, ?_⟩
    exact InducedCategory.hom_ext (F := StrictPair.view)
      (X := pair L H S U W a) (Y := pair L H S U W b)
      (f := (project L H S U W).map d) (g := f) hg

end SHIGURE.Ariadne.Replacement
