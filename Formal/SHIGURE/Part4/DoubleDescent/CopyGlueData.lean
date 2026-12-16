import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueComponent

/-!
# Native descent at a point of a common splitting chart in Section 10.1

## Implementation notes

The overlap isomorphisms of Definition 10.2 are read at a single point.
Their composition law follows by cancellation through the common sheaf
model, even when the transition tables vary over the chart. Restriction
is checked on the original carriers to remove the transports introduced
by the Chapter 3 reduct.
-/

noncomputable section
namespace SHIGURE.CopyGlue
open AlgebraicGeometry CategoryTheory DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead Inclusion.Native

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

/-- The original carrier functions detect equality of overlap arrows in Definition 10.2. -/
private theorem component_ext {M : Models U} {N : Models V} {a : W ≤ U} {b : W ≤ V}
    {f g : M.restrict a ⟶ N.restrict b}
    (h : ∀ (s : SortName W) (z : M.obj.carrier s.val),
      component f s.val s.property z = component g s.val s.property z) : f = g := by
  apply Models.hom_ext
  intro s hs y
  have e := h ⟨s, hs⟩ (cast (M.obj.restrict_carrier a hs) y)
  simpa only [component, cast_cast, cast_eq] using
    congrArg (cast (N.obj.restrict_carrier b hs).symm) e

/-- A chart followed by its inverse cancels at both restriction stages. -/
private theorem diagonal {C : Type*} [Category* C] {X Y Z : C} (f : X ≅ Y) (g : Y ≅ Z) :
    f.hom ≫ (g.hom ≫ g.inv) ≫ f.inv = 𝟙 X := by simp

/-- In the cocycle of Definition 10.2 the two maps via the middle chart cancel. -/
private theorem triangle {C : Type*} [Category* C] {X Y Z X' Y' Z' T : C}
    (f : X ≅ X') (p : X' ≅ T) (g : Y ≅ Y') (q : Y' ≅ T) (h : Z ≅ Z') (r : Z' ≅ T) :
    (f.hom ≫ (p.hom ≫ q.inv) ≫ g.inv) ≫ (g.hom ≫ (q.hom ≫ r.inv) ≫ h.inv) =
      f.hom ≫ (p.hom ≫ r.inv) ≫ h.inv := by simp

variable (D : Frames K A) (x : S) {i j l : K.Index}

/-- The same chart components are used on every smaller overlap in Definition 10.2. -/
theorem step_restrict (a : W ≤ K.piece i) (b : W ≤ K.piece j) (r : V ≤ W) :
    Inclusion.pull (DeclarationContext.modelPresheaf P) (h := b) (k := a) (A := D.model j) (B := D.model i)
      (step D x i j a b).hom r = (step D x i j (r.trans a) (r.trans b)).hom := by
  apply component_ext (M := D.model j) (N := D.model i) (a := r.trans b) (b := r.trans a)
  intro s z
  exact (component_pull (A := D.model j) (B := D.model i) (a := b) (b := a)
    (step D x i j a b).hom s.val r s.property z).trans
    ((step_component D x a b (includeSort r s) z).trans
      (step_component D x (r.trans a) (r.trans b) s z).symm)

/-- The arrow of Section 10.1 passes through the common sheaf model before evaluation. -/
private theorem step_hom (a : W ≤ K.piece i) (b : W ≤ K.piece j) :
    (step D x i j a b).hom = atPoint x ((restriction S b (D.model j)).hom ≫
      ((patch D j b).hom ≫ (patch D i a).inv) ≫ (restriction S a (D.model i)).inv) := rfl

/-- Point evaluation preserves the diagonal normalization in Definition 10.2. -/
theorem step_unit (a : W ≤ K.piece i) :
    (step D x i i a a).hom = 𝟙 ((D.model i).restrict a) := by
  rw [step_hom, diagonal, atPoint_id]

/-- Evaluating the three changes of frame at the same point gives the native cocycle. -/
theorem step_cocycle (a : W ≤ K.piece i) (b : W ≤ K.piece j) (c : W ≤ K.piece l) :
    (step D x j l b c).hom ≫ (step D x i j a b).hom = (step D x i l a c).hom := by
  rw [step_hom, step_hom, step_hom, ← atPoint_comp, triangle]

/-- The native datum of Definition 10.2 to which Theorem 10.3 applies on this chart. -/
def datum : Inclusion.Data (DeclarationContext.modelPresheaf P) K.piece where
  obj i := D.model i
  iso i j _ a b := step D x i j a b
  restrict _ _ _ _ a b r := step_restrict D x a b r
  unit _ _ a := step_unit D x a
  cocycle _ _ _ _ a b c := step_cocycle D x a b c

end SHIGURE.CopyGlue
