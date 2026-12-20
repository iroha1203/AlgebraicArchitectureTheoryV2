import Formal.SHIGURE.Part6.RepairObservation.Network.Equivalence
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # All scope inclusions in Proposition 21.2

## Implementation notes

Include the two original subgroups in the larger scope, on the edge
values and on each vertex label. This makes the squares commute by
the component formulas, independently of whether any scope has a point.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
open Freeze EquationAction
variable {S} {T W : Set L.Candidate}

/-- Include a solution of (21.1) into any larger permission set without
changing previously assigned values. -/
def widen (i : S ⊆ T) :
    F.Solutions L k lin C fixed aff S v ⥤ F.Solutions L k lin C fixed aff T v where
  obj x := points (edgeD L k lin T) (vertexD L k lin T) _ _
    ⟨L.inc1 (F.op 0) i ⟨(value x).val, (value x).property⟩, equation x⟩
  map {x y} f := move _ _ (L.inc0 (F.op 0) i ⟨(label f).val, (label f).property⟩) (by
    apply Subtype.ext
    have h := congrArg Subtype.val (target f)
    exact h)
  map_id _ := hom_ext rfl
  map_comp _ _ := by
    apply hom_ext
    apply Subtype.ext
    funext w
    rfl

/-- Enlargement retains the original value on every edge. -/
theorem widen_value (i : S ⊆ T) (x : F.Solutions L k lin C fixed aff S v) :
    (value ((F.widen L k lin C fixed aff v i).obj x)).val = (value x).val := rfl

/-- Enlargement retains the entire comparison, including its kernel part. -/
theorem widen_label (i : S ⊆ T) {x y : F.Solutions L k lin C fixed aff S v} (f : x ⟶ y) :
    (label ((F.widen L k lin C fixed aff v i).map f)).val = (label f).val := rfl

/-- A scope included into itself leaves the action groupoid unchanged. -/
theorem widen_id (S : Set L.Candidate) :
    F.widen L k lin C fixed aff v (Set.Subset.refl S) = 𝟭 _ := rfl

/-- Direct and successive inclusions induce the same action functor. -/
theorem widen_comp (i : S ⊆ T) (j : T ⊆ W) :
    F.widen L k lin C fixed aff v i ⋙ F.widen L k lin C fixed aff v j =
      F.widen L k lin C fixed aff v (i.trans j) := rfl

/-- Proposition 21.2. Realization of the actual operations and morphisms
commutes strictly with enlargement of permissions. -/
theorem equivalence_widen (i : S ⊆ T) :
    F.widen L k lin C fixed aff v i ⋙ (F.equivalence L k lin same C fixed aff T v).functor =
      (F.equivalence L k lin same C fixed aff S v).functor ⋙
        repairInclusion L (F.frame v) i := rfl

/-- Proposition 21.2. The inverse coordinate map has the same compatibility
for all actual repair groupoids. -/
theorem equivalence_widen_inverse (i : S ⊆ T) :
    repairInclusion L (F.frame v) i ⋙ (F.equivalence L k lin same C fixed aff T v).inverse =
      (F.equivalence L k lin same C fixed aff S v).inverse ⋙
        F.widen L k lin C fixed aff v i := rfl

end SHIGURE.Ariadne.InputFamily
