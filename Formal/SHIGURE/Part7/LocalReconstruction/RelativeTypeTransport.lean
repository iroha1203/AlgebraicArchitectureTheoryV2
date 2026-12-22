import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypeGraphs

/-! # Primitive transport on the local rule tables (Setting 22.4)

## Implementation notes

Compose the graph functions at the data and parameter levels. This gives
an action on the local rules before any expression is evaluated. The
square on expressions uses the syntax tree, so it also detects changes
to parameters lost by evaluation. Only the two vertical readings are
invertible. The horizontal transport may identify distinct candidates.
-/

noncomputable section

universe r u

namespace SHIGURE.Reconstruction.Relative.TypeGraphs

open ConstrainedChanges

variable {S : RuleShape.{r}} {H K J : RuleData.{r,u} S}

/-- Compose primitive actions on the actual parameter and ordered input tuple. -/
def chain (f : RuleMap H K) (g : RuleMap K J) : RuleMap H J where
  onData i x := g.onData i (f.onData i x)
  onParameter r p := g.onParameter r (f.onParameter r p)
  domain_mem r x := g.domain_mem r ⟨_, f.domain_mem r x⟩
  interpret_comm r x := by
    rw [f.interpret_comm]
    exact g.interpret_comm r ⟨_, f.domain_mem r x⟩

variable (d : Labels H) (e : Labels K) (Q : AdmissibleData H) (V : AdmissibleData K)

/-- Primitive actions in local names and in the original names determine each
other, including on data which cannot occur in an admissible output. -/
def localize : RuleMap H K ≃ RuleMap (d.view Q).rules (e.view V).rules where
  toFun f := chain (d.assemble Q) (chain f (e.read V))
  invFun g := chain (d.read Q) (chain g (e.assemble V))
  left_inv f := by
    apply RuleMap.ext
    · funext i x
      change (e.data i).symm (e.data i (f.onData i ((d.data i).symm (d.data i x)))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · funext r p
      change (e.parameter r).symm (e.parameter r
        (f.onParameter r ((d.parameter r).symm (d.parameter r p)))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv g := by
    apply RuleMap.ext
    · funext i x
      change e.data i ((e.data i).symm (g.onData i (d.data i ((d.data i).symm x)))) = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · funext r p
      change e.parameter r ((e.parameter r).symm
        (g.onParameter r (d.parameter r ((d.parameter r).symm p)))) = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (f : RuleMap H K)

/-- The local action on each datum reads the transported datum. -/
theorem localize_data (i) (x : H.Data i) :
    (localize d e Q V f).onData i (d.data i x) = e.data i (f.onData i x) := by
  change e.data i (f.onData i ((d.data i).symm (d.data i x))) = _
  rw [Equiv.symm_apply_apply]

/-- The local action on a parameter retains its own graph entry. -/
theorem localize_parameter (r) (p : H.Parameter r) :
    (localize d e Q V f).onParameter r (d.parameter r p) =
      e.parameter r (f.onParameter r p) := by
  change e.parameter r (f.onParameter r ((d.parameter r).symm (d.parameter r p))) = _
  rw [Equiv.symm_apply_apply]

/-- The predicate checks on all types agree in both formats. -/
theorem localize_preserves :
    (localize d e Q V f).PreservesAdmissible (d.view Q).predicates (e.view V).predicates ↔
      f.PreservesAdmissible Q V := by
  constructor
  · intro h i x hx
    have hv := h i _ ((d.admissible_iff Q i x).mp hx)
    rw [localize_data] at hv
    exact (e.admissible_iff V i _).mpr hv
  · intro h i x hx
    obtain ⟨y, rfl⟩ := (d.data i).surjective x
    rw [localize_data]
    exact (e.admissible_iff V i _).mp (h i y ((d.admissible_iff Q i y).mpr hx))

/-- Structural induction keeps every rule symbol and each occurrence of its parameter. -/
theorem expression {i} (x : RuleExpr H i) :
    (localize d e Q V f).expression ((d.read Q).expression x) =
      (e.read V).expression (f.expression x) := by
  induction x with
  | app r p xs ih =>
    change RuleExpr.app r ((localize d e Q V f).onParameter r (d.parameter r p))
      (fun j => (localize d e Q V f).expression ((d.read Q).expression (xs j))) =
      RuleExpr.app r (e.parameter r (f.onParameter r p))
        (fun j => (e.read V).expression (f.expression (xs j)))
    rw [localize_parameter, funext ih]

/-- The transport of a defined tree is computed inside the local syntax. -/
theorem candidate {i} (x : RuleCandidate H i) :
    (localize d e Q V f).candidate (d.candidates Q i x) =
      e.candidates V i (f.candidate x) :=
  Subtype.ext (expression d e Q V f x.val)

/-- Conversely, assembling a transported local candidate returns the
transport of its assembly. No surjectivity of the rule map is used. -/
theorem candidate_inverse {i} (x : RuleCandidate (d.view Q).rules i) :
    (e.candidates V i).symm ((localize d e Q V f).candidate x) =
      f.candidate ((d.candidates Q i).symm x) := by
  obtain ⟨y, rfl⟩ := (d.candidates Q i).surjective x
  rw [candidate, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end SHIGURE.Reconstruction.Relative.TypeGraphs
