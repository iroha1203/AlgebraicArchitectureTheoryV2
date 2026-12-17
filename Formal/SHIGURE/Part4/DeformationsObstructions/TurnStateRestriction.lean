import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphCover
import Mathlib.CategoryTheory.Types.Basic

/-! # Restriction of the original states on the full intersection diagram -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ} [NeZero m]
namespace Graph

open CategoryTheory Opposite Cech
variable (G : Graph V E) (c : E → ZMod m)
variable {A B : Set (V ⊕ E)}

/-- Forget the vertices outside the smaller region. -/
def cut (h : A ⊆ B) (p : G.State c B) : G.State c A :=
  ⟨fun x => p.val ⟨x.val,h x.property⟩,fun e he hs ht => p.property e (h he) (h hs) (h ht)⟩

/-- Restriction of a lift independently of all permutations. -/
def cutLift (h : A ⊆ B) (x : G.Lift c B) : G.Lift c A :=
  ⟨fun v => x.val ⟨v.val,h v.property⟩,fun e he hs ht => x.property e (h he) (h hs) (h ht)⟩

/-- The comparison on states is natural on all inclusions of regions. -/
theorem natural (h : A ⊆ B) (p : G.State c B) :
    G.cutLift c h (G.evaluateState c B p) = G.evaluateState c A (G.cut c h p) := rfl

variable (U : I → Set (V ⊕ E))

/-- Semantic states with the restriction of the original permutation families. -/
def semantic : (Region U)ᵒᵖ ⥤ Type u where
  obj A := G.State c A.unop.val
  map f := ↾(G.cut c (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Equation lifts with their own restriction maps. -/
def equationLifts : (Region U)ᵒᵖ ⥤ Type u where
  obj A := G.Lift c A.unop.val
  map f := ↾(G.cutLift c (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

end Graph
end SHIGURE.Rotation
