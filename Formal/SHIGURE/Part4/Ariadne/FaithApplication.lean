import Formal.SHIGURE.Part4.Ariadne.FaithInclusion

/-! # All vertical comparisons for the fixed subcategories in Proposition 11.5a

## Implementation notes

The two presentations apply to the same original repair or triple.
In particular the fixed and forbidden edge records are retained. Only
the shape used when checking a comparison changes. Its underlying
natural isomorphism still covers the entire ambient diagram.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

open FixedShape

variable (h : L.P.Fixed H)

/-- Strict reidentifications are exactly the vertical comparisons over the fixed vertices. -/
def Repair.pointsEquiv (A B : Repair H L S) :
    (A ⟶ B) ≃ {f : atPoints _ _ (A.rigid.completion h) ⟶ atPoints _ _ (B.rigid.completion h) //
      ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))} :=
  (completeRepairHomEquiv H L S h A B).trans
    ((pointsHomEquiv L.P.index (L.P.fixedDiagram H h) (A.rigid.completion h)
      (B.rigid.completion h)).subtypeEquiv (fun _ => Iff.rfl))

/-- The same test recovers both halves of a general comparison. -/
def Moved.pointsEquiv (A B : Moved H L S) :
    (A ⟶ B) ≃ {f : atPoints _ _ (A.completion h) ⟶ atPoints _ _ (B.completion h) //
      ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))} :=
  (Moved.completionHomEquiv A B h).trans
    ((pointsHomEquiv _ _ (A.completion h) (B.completion h)).subtypeEquiv (fun _ => Iff.rfl))

/-- Keeping all images of fixed edges gives the same strict comparisons.
The source repair supplies the compatibility needed to form the reference. -/
def Repair.imageEquiv (A B : Repair H L S) :
    (A ⟶ B) ≃ {f : atImage _ _ (A.compatible h) (A.rigid.completion h) ⟶
      atImage _ _ (A.compatible h) (B.rigid.completion h) //
      ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))} :=
  (completeRepairHomEquiv H L S h A B).trans
    ((imageHomEquiv _ _ (A.compatible h) (A.rigid.completion h)
      (B.rigid.completion h)).subtypeEquiv (fun _ => Iff.rfl))

/-- General identifications descend to the fixed image with all comparisons. -/
def Moved.imageEquiv (A B : Moved H L S) :
    (A ⟶ B) ≃ {f : atImage _ _ (A.compatible h) (A.completion h) ⟶
      atImage _ _ (A.compatible h) (B.completion h) //
      ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))} :=
  (Moved.completionHomEquiv A B h).trans
    ((imageHomEquiv _ _ (A.compatible h) (A.completion h)
      (B.completion h)).subtypeEquiv (fun _ => Iff.rfl))

end SHIGURE.Ariadne
