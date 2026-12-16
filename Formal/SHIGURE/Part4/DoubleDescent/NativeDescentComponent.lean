import Formal.SHIGURE.Part4.DoubleDescent.InclusionNative

/-!
# Reading an overlap map on the original native carriers

## Implementation notes

Restriction in Chapter 3 replaces omitted sorts by a singleton and
transports all retained carriers by equality. Undo these transports
on the two ends, so a further restriction has no effect on the map
of any retained sort.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U V W Z T : DeclarationContext P}
  {A : Models U} {B : Models V} {D : Models T} {a : W ≤ U} {b : W ≤ V} {d : W ≤ T}
  (f : A.restrict a ⟶ B.restrict b) (s : P.signature.SortType)
  (hs : Declaration.sort s ∈ W.declarations)

/-- View the map on a common sort as a function on the full local carriers. -/
def component (x : A.obj.carrier s) : B.obj.carrier s :=
  cast (B.obj.restrict_carrier b hs) (Models.onSort f s hs
    (cast (A.obj.restrict_carrier a hs).symm x))

/-- Diagonal normalization on a sort. -/
theorem component_id (x : A.obj.carrier s) :
    component (𝟙 (A.restrict a)) s hs x = x := by
  simp [component]

/-- Composition on overlaps is ordinary composition of functions on each sort. -/
theorem component_comp (g : B.restrict b ⟶ D.restrict d) (x : A.obj.carrier s) :
    component (f ≫ g) s hs x = component g s hs (component f s hs x) := by
  simp [component]

/-- The function on a retained sort is unchanged by further restriction. -/
theorem component_pull (r : Z ≤ W) (hz : Declaration.sort s ∈ Z.declarations)
    (x : A.obj.carrier s) :
    component (a := r.trans a) (b := r.trans b) (A := A) (B := B)
      (pull (modelPresheaf P) (h := a) (k := b) (A := A) (B := B) f r) s hz x =
      component f s (r hz) x := by
  change component (eqToHom (A.restrict_comp a r).symm ≫
    (DeclarationContext.res r).map f ≫ eqToHom (B.restrict_comp b r)) s hz x = _
  simp only [component, Models.comp_onSort, Models.eqToHom_onSort, res_onSort,
    selectedMap_apply, cast_cast]

end SHIGURE.Inclusion.Native
