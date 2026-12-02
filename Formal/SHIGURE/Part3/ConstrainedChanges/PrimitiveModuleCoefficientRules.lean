import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveModuleCoefficientData
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientConditionalFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.ExpandedEndpointTransport

/-!
# Based rank-one records for a coefficient rule

The basis fixes both endpoints to the regular module. Before choosing any
rule, every linear endomorphism of this module is a possible state. Its value
at the basis vector recovers the full map, and comparisons preserve this
coordinate because they fix both based endpoints.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveModuleRules

open CategoryTheory PrimitiveRecords PrimitiveModuleCoefficients

/-- Coefficient algebras for extension from the integer ground ring. -/
abbrev Coeff := CommAlgCat.{0} ℤ

/-- The display retains the original module and its linear maps under scalar extension. -/
abbrev display := FamilyComparison.identity moduleFamily

/-- The chosen basis fixes one regular module as the endpoint in each coefficient fiber. -/
abbrev basedEndpoint (R : Coeff) : Discrete Unit ⥤ ModuleCat.{0} R :=
  (Functor.const _).obj (regular R)

/-- No additional witness is specified beyond the two fixed bases. -/
abbrev marks (R : Coeff) :
    Decorations (basedEndpoint R ⋙ display.app R) (basedEndpoint R ⋙ display.app R) :=
  ((Functor.const _).obj (Cat.of (Discrete Unit))).toPseudoFunctor'

/-- The based diagram with a specified linear endomorphism as its original state. -/
def recordOfMap (R : Coeff) (u : regular R ⟶ regular R) : Raw (marks R) :=
  record (marks R) ⟨⟨⟨()⟩, ⟨()⟩, u⟩⟩ ⟨()⟩

/-- The original state of the raw record in its actual category of modules. -/
abbrev rawState (R : Coeff) (x : Raw (marks R)) : regular R ⟶ regular R :=
  state (marks R) x

/-- A scalar is an independently specified record of multiplication on the regular module. -/
def scalarRecord (R : Coeff) (t : R) : Raw (marks R) := recordOfMap R (scalarState R t)

/-- Read the coordinate of an arbitrary raw linear state at the fixed basis vector. -/
def coordinate (R : Coeff) (x : Raw (marks R)) : R := rawState R x (1 : R)

/-- The state of a scalar record takes its specified value on the basis vector. -/
theorem coordinate_scalarRecord (R : Coeff) (t : R) : coordinate R (scalarRecord R t) = t := by
  change t * 1 = t
  exact mul_one t

/-- A linear endomorphism of the regular module is multiplication by its value at one. -/
theorem recoverState (R : Coeff) (x : Raw (marks R)) :
    scalarState R (coordinate R x) = rawState R x := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change rawState R x (1 : R) * z = rawState R x z
  rw [mul_comm]
  simpa only [smul_eq_mul, mul_one] using ((rawState R x).hom.map_smul z (1 : R)).symm

/-- Rebuilding from a raw state's two fixed endpoints recovers the entire based record. -/
theorem recordOfMap_state (R : Coeff) (x : Raw (marks R)) : recordOfMap R (rawState R x) = x := by
  rcases x with ⟨⟨⟨⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, u⟩⟩, ⟨⟨⟩⟩⟩⟩
  rfl

/-- Every untested record has a unique scalar coordinate that reconstructs it, including its marks. -/
theorem scalarRecord_coordinate (R : Coeff) (x : Raw (marks R)) : scalarRecord R (coordinate R x) = x :=
  (congrArg (recordOfMap R) (recoverState R x)).trans (recordOfMap_state R x)

/-- Keeping both bases fixed forces every genuine raw comparison to preserve the state coordinate. -/
theorem coordinate_comparison (R : Coeff) {x y : Raw (marks R)} (g : x ⟶ y) :
    coordinate R x = coordinate R y := by
  have h := square (marks R) g
  change 𝟙 _ ≫ rawState R y = rawState R x ≫ 𝟙 _ at h
  simp only [Category.id_comp, Category.comp_id] at h
  exact congrArg (fun u : regular R ⟶ regular R => u (1 : R)) h.symm

/-- The constant decoration category has at most one comparison between any pair of marks. -/
private theorem markHomUnique {x y : Discrete Unit} (f g : x ⟶ y) : f = g := Subsingleton.elim _ _

/-- Two comparisons between the same based records agree at both endpoints and on the unique mark. -/
instance basedComparisonSubsingleton (R : Coeff) (x y : Raw (marks R)) : Subsingleton (x ⟶ y) where
  allEq g h := by
    apply Core.hom_ext
    have baseEq : g.iso.hom.base = h.iso.hom.base := by
      apply Core.hom_ext
      apply Comma.hom_ext <;> exact Subsingleton.elim _ _
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ baseEq (markHomUnique _ _)

end SHIGURE.ConstrainedChanges.PrimitiveModuleRules
