import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleFamily
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRules

/-! # Reading the transport of typed rules (Definition 8.1 and Setting 22.4)

## Implementation notes

Store graphs separately on every data type and every parameter type, even when
no closed output uses the type. For each legal tuple the first test supplies
the target domain witness used by the second test. No test of surjectivity or
reflection of definedness is made across a change of coefficients.
-/

noncomputable section

universe r u

namespace SHIGURE.Reconstruction.Relative.TypeGraphs

open ConstrainedChanges Geometry

variable {S : RuleShape.{r}} (H K : RuleData.{r,u} S)

/-- The two primitive function families before testing any application. -/
abbrev Actions :=
  (∀ i, H.Data i → K.Data i) × (∀ r, H.Parameter r → K.Parameter r)

/-- Check both the domain and the value at each legal argument tuple. -/
structure Valid (a : Actions H K) : Prop where
  /-- The target application is defined. -/
  domain (r : S.Rule) (x : H.domain r) :
    (a.2 r x.val.1, fun i => a.1 _ (x.val.2 i)) ∈ K.domain r
  /-- Interpreting the transported tuple gives the transported result. -/
  value (r : S.Rule) (x : H.domain r) :
    a.1 _ (H.interpret r x) =
      K.interpret r ⟨(a.2 r x.val.1, fun i => a.1 _ (x.val.2 i)), domain r x⟩

/-- Each valid pair of actions gives exactly one primitive rule map. -/
def maps : {a : Actions H K // Valid H K a} ≃ RuleMap H K where
  toFun a := ⟨a.val.1, a.val.2, a.property.domain, a.property.value⟩
  invFun f := ⟨(f.onData, f.onParameter), f.domain_mem, f.interpret_comm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent graph tables with just the two primitive tests. -/
def rows : Rows (RuleMap H K) :=
  (((Rows.graphs H.Data K.Data).pair (Rows.graphs H.Parameter K.Parameter)).check
    (Valid H K)).pack (maps H K)

variable (t : (rows H K).Data)

/-- The entry on any data type, including an auxiliary type. -/
theorem data_entry (i : S.TypeName) (x : H.Data i) (y : K.Data i) :
    t.val.1.graph i x y ↔ ((rows H K).assemble t).onData i x = y :=
  MapTable.graph_iff _ _ _ _

/-- Every parameter is queried, including parameters of nullary operations. -/
theorem parameter_entry (r : S.Rule) (x : H.Parameter r) (y : K.Parameter r) :
    t.val.2.graph r x y ↔ ((rows H K).assemble t).onParameter r x = y :=
  MapTable.graph_iff _ _ _ _

/-- The admissibility test checks the image of every positive input bit.
Negative answers across a coefficient arrow need not stay negative. -/
theorem preserves_iff (Q : AdmissibleData H) (Q' : AdmissibleData K) :
    ((rows H K).assemble t).PreservesAdmissible Q Q' ↔
      ∀ i x y, x ∈ Q i → t.val.1.graph i x y → y ∈ Q' i := by
  constructor
  · intro h i x y hx hy
    rw [← (data_entry H K t i x y).mp hy]
    exact h i x hx
  · intro h i x hx
    exact h i x _ hx ((data_entry H K t i x _).mpr rfl)

end SHIGURE.Reconstruction.Relative.TypeGraphs
