import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisonGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisCoefficientTransport

/-! # Arbitrary coefficient changes on all original comparisons

Implementation notes: coefficient transport restricts the independently supplied
native families to algebras over the new ring. Their original primitive equations
and square remain valid on those algebras. The action-groupoid functor transports
basis labels entry by entry, and the Hom correspondence gives a commuting square
of actual functors. No flatness or invertibility of the state arrow is used.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R S : Type u} [CommRing R] [CommRing S]

namespace NaturalLinearStateIso

variable {σ : Type u} {m : σ → ℕ}

/-- Restrict both independent inverse families to algebras over the new coefficient ring. -/
def baseChange (c : NaturalLinearStateIso R m) (f : R →+* S) : NaturalLinearStateIso S m where
  hom := c.hom.semanticBaseChange f
  inv := c.inv.semanticBaseChange f
  hom_inv_id := by
    apply NaturalLinearStateFamily.ext
    intro U inst alg s x
    letI : Algebra R U := Algebra.compHom U f
    exact c.inv_hom_apply U s x
  inv_hom_id := by
    apply NaturalLinearStateFamily.ext
    intro U inst alg s x
    letI : Algebra R U := Algebra.compHom U f
    exact c.hom_inv_apply U s x

/-- Extracting the transported independent isomorphism gives entrywise transported GL elements. -/
theorem baseChange_toBasisFamily (c : NaturalLinearStateIso R m) (f : R →+* S) :
    (c.baseChange f).toBasisFamily = PolynomialBasisFamily.mapRing f c.toBasisFamily := by
  funext s
  apply Units.ext
  exact congrFun (c.hom.matrices_semanticBaseChange f) s

end NaturalLinearStateIso

namespace NaturalLinearModelIso

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : T.signature.SortType → ℕ} {A B : NaturalModel R T m}

/-- Every original primitive equation is retained on the restricted coefficient algebras. -/
def baseChange (c : NaturalLinearModelIso A B) (f : R →+* S) :
    NaturalLinearModelIso (A.baseChange f) (B.baseChange f) where
  toNaturalLinearStateIso := c.toNaturalLinearStateIso.baseChange f
  total_comm U _ _ t xs := by
    letI : Algebra R U := Algebra.compHom U f
    exact c.total_comm U t xs
  quantity_comm U _ _ q xs := by
    letI : Algebra R U := Algebra.compHom U f
    exact c.quantity_comm U q xs

end NaturalLinearModelIso

variable {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
  {E₁ : I₁ → ActualPolynomialEquation sig₁}
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {a : sig₀.SortType → ℕ} {b : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
  {D : MovingFixedData R i a b K ρ}

namespace NaturalLinearComparison

variable {p q r : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- Transport all independently supplied comparison data and the original square. -/
def baseChange (c : NaturalLinearComparison p q) (f : R →+* S) :
    NaturalLinearComparison (p.baseChange f) (q.baseChange f) where
  sourceIso := c.sourceIso.baseChange f
  targetIso := c.targetIso.baseChange f
  source_fixed U _ _ s x := by
    letI : Algebra R U := Algebra.compHom U f
    exact c.source_fixed U s x
  target_fixed U _ _ s x := by
    letI : Algebra R U := Algebra.compHom U f
    exact c.target_fixed U s x
  comm U _ _ s x := by
    letI : Algebra R U := Algebra.compHom U f
    exact c.comm U s x

/-- On every target algebra the transported comparison is the same original Part I
primitive comparison, evaluated with restricted coefficients. -/
theorem baseChange_primitiveComparison (c : NaturalLinearComparison p q) (f : R →+* S)
    (U : Type u) [CommRing U] [Algebra S U] :
    letI : Algebra R U := Algebra.compHom U f
    (c.baseChange f).primitiveComparison U = c.primitiveComparison U := by
  letI : Algebra R U := Algebra.compHom U f
  apply SemanticChanges.PrimitiveComparison.ext <;> apply Iso.ext <;> apply Model.hom_ext
  all_goals intros; rfl

/-- Coefficient transport retains the original native comparison identity. -/
theorem baseChange_refl (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (f : R →+* S) :
    (refl p).baseChange f = refl (p.baseChange f) := by
  apply ext <;> apply NaturalLinearModelIso.ext <;> rfl

/-- Composition of all original comparisons commutes with coefficient transport. -/
theorem baseChange_trans (c : NaturalLinearComparison p q) (d : NaturalLinearComparison q r)
    (f : R →+* S) : (c.trans d).baseChange f = (c.baseChange f).trans (d.baseChange f) := by
  apply ext <;> apply NaturalLinearModelIso.ext <;> rfl

/-- Inversion of comparison endpoints is retained under arbitrary coefficient maps. -/
theorem baseChange_symm (c : NaturalLinearComparison p q) (f : R →+* S) :
    c.symm.baseChange f = (c.baseChange f).symm := by
  apply ext <;> apply NaturalLinearModelIso.ext <;> rfl

/-- Transport an action arrow using the existing whole-point basis equivariance. -/
def baseChangeActionWitness (w : {g : MovingBasisGroup D // p.changeBasis g = q})
    (f : R →+* S) :
    {g : MovingBasisGroup (D.baseChange f) // (p.baseChange f).changeBasis g = q.baseChange f} :=
  ⟨MovingBasisGroup.mapRing D f w.val, by
    calc
      (p.baseChange f).changeBasis (MovingBasisGroup.mapRing D f w.val) =
          (p.changeBasis w.val).baseChange f := (p.changeBasis_baseChange w.val f).symm
      _ = q.baseChange f := congrArg (fun t => t.baseChange f) w.property⟩

/-- All original comparisons, rather than selected generated comparisons, retain their
recovered group labels under arbitrary coefficient changes. -/
theorem baseChange_toBasisGroup (c : NaturalLinearComparison p q) (f : R →+* S) :
    (c.baseChange f).toBasisGroup = MovingBasisGroup.mapRing D f c.toBasisGroup := by
  apply Subtype.ext
  apply Prod.ext
  · exact c.sourceIso.toNaturalLinearStateIso.symm.baseChange_toBasisFamily f
  · exact c.targetIso.toNaturalLinearStateIso.symm.baseChange_toBasisFamily f

/-- The forward all-Hom correspondence commutes with arbitrary coefficient maps. -/
theorem ofActionWitness_baseChange
    (w : {g : MovingBasisGroup D // p.changeBasis g = q}) (f : R →+* S) :
    ofActionWitness (baseChangeActionWitness w f) = (ofActionWitness w).baseChange f := by
  apply ext <;> apply NaturalLinearModelIso.ext
  · rw [ofActionWitness_source_hom]
    change (PolynomialBasisFamily.mapRing f w.val.val.1)⁻¹.natural =
      (ofActionWitness w).sourceIso.hom.semanticBaseChange f
    rw [ofActionWitness_source_hom, ← map_inv (PolynomialBasisFamily.mapRing f),
      PolynomialBasisFamily.mapRing_natural]
  · rw [ofActionWitness_source_inv]
    change (PolynomialBasisFamily.mapRing f w.val.val.1).natural =
      (ofActionWitness w).sourceIso.inv.semanticBaseChange f
    rw [ofActionWitness_source_inv, PolynomialBasisFamily.mapRing_natural]
  · rw [ofActionWitness_target_hom]
    change (PolynomialBasisFamily.mapRing f w.val.val.2)⁻¹.natural =
      (ofActionWitness w).targetIso.hom.semanticBaseChange f
    rw [ofActionWitness_target_hom, ← map_inv (PolynomialBasisFamily.mapRing f),
      PolynomialBasisFamily.mapRing_natural]
  · rw [ofActionWitness_target_inv]
    change (PolynomialBasisFamily.mapRing f w.val.val.2).natural =
      (ofActionWitness w).targetIso.inv.semanticBaseChange f
    rw [ofActionWitness_target_inv, PolynomialBasisFamily.mapRing_natural]

end NaturalLinearComparison

/-- Coefficient transport acts on the entire groupoid of original native comparisons. -/
def basedPolynomialChangesBaseChange (f : R →+* S) :
    BasedPolynomialChanges (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D) ⥤
      BasedPolynomialChanges (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D.baseChange f) where
  obj p := ⟨p.point.baseChange f⟩
  map c := c.baseChange f
  map_id p := NaturalLinearComparison.baseChange_refl p.point f
  map_comp c d := NaturalLinearComparison.baseChange_trans c d f

/-- The original right-action groupoid transports via the fixed-sort group homomorphism. -/
def movingBasisActionBaseChange (f : R →+* S) :
    MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D) ⥤
      MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D.baseChange f) where
  obj p := ⟨p.point.baseChange f⟩
  map w := NaturalLinearComparison.baseChangeActionWitness w f
  map_id _ := Subtype.ext (map_one (MovingBasisGroup.mapRing D f))
  map_comp c d := Subtype.ext (map_mul (MovingBasisGroup.mapRing D f) c.val d.val)

/-- Proposition 7.9(2,4): the full comparison reconstruction commutes as actual functors
with every coefficient-ring homomorphism. -/
theorem movingBasisActionFunctor_baseChange (f : R →+* S) :
    movingBasisActionBaseChange (D := D) (d₀ := d₀) (d₁ := d₁) f ⋙ movingBasisActionFunctor =
      movingBasisActionFunctor ⋙ basedPolynomialChangesBaseChange f := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (h_map := ?_)
  intro p q w
  exact NaturalLinearComparison.ofActionWitness_baseChange w f

end SHIGURE.PolynomialRealizations
