import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPins
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChartObject

/-! # Same-frame original chart morphisms and all four pin values

The source and target here are exactly the lawful sheaf models extracted by
PolynomialCandidateFullObject. All interpreted changes are read through the
existing all-H equivalence. Its point readout and the module-pin iff use the
same original frames and Gamma-Spec normalization. No completed comparison,
global marking or overlap certificate is an additional input.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChartMorphisms
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open scoped Matrix

variable {R : Type u} [CommRing R]
  {S T : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
  (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
  (B : SheafPolynomialModel (Spec (.of R)) T n e.toSheaf)
  (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
  (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
  (i : Interpretation S T) (H : SheafPolynomialChange i A B)

/-- The actual all-H chart change is the very same normalized rectangular
matrix action on every algebra. Both existing public point readouts are
applied to one original module point; no private proof is duplicated. -/
theorem change_value (K : Type u) [CommRing K] [Algebra R K]
    (s : S.signature.SortType) (x : Fin (m s) → K) :
    (specFreeChartChangeEquiv d e A B source target i H).val.app K s x =
      (freeChartLinearMapMatrixEquiv (source s) (target (i.onSort s)) (H.onSort s)).map
        ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ x := by
  letI : Algebra Γ(Spec (.of R), ⊤) K := Algebra.compHom K
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  rw [specFreeChartChangeEquiv_carriers]
  obtain ⟨point, rfl⟩ := (freeChartCarrierPointEquiv m A.str.carrier source K s).surjective x
  exact (specFreeChartCarrierNaturalsEquiv_point m n A.str.carrier B.str.carrier
      source target i.onSort H.onSort K s point).trans
    (freeChartLinearMapMatrix_point m n A.str.carrier B.str.carrier
      source target s (i.onSort s) (H.onSort s) K point)

/-- Original shared-source, shared-target and fixed-name module pins are
exactly their all-algebra full-vector conditions on the same extracted
primitive-preserving change, with the original prescribed rank cast. -/
theorem name_pin_iff_vectors (s : S.signature.SortType) (rankEq : n (i.onSort s) = m s) :
    (source s).hom ≫ H.onSort s =
      (eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))) rankEq)).inv ≫
        (target (i.onSort s)).hom ↔
    ∀ (K : Type u) [CommRing K] [Algebra R K] (x : Fin (m s) → K),
      (specFreeChartChangeEquiv d e A B source target i H).val.app K s x =
        cast (congrArg (fun r => Fin r → K) rankEq.symm) x := by
  have reading := PolynomialCandidateOriginalPins.framed_name_pin_iff_vectors
    (source s) (target (i.onSort s)) (H.onSort s) rankEq
  constructor
  · intro h K _ _ x
    exact (change_value d e A B source target i H K s x).trans (reading.1 h K x)
  · intro h
    apply reading.2
    intro K _ _ x
    exact (change_value d e A B source target i H K s x).symm.trans (h K x)

/-- A rank-one original section reads its own original column zero on all
coefficient algebras. This uses no extra choice of parameter value. -/
theorem parameter_column {F : (Spec (.of R)).Modules} {r : ℕ}
    (frame : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) r ≅ F)
    (p : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ F)
    (K : Type u) [CommRing K] [Algebra R K] :
    (freeChartLinearMapMatrixEquiv (Iso.refl _) frame p).map
        ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
      (fun _ : Fin 1 => 1) =
    fun j => algebraMap R K ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
      (freeChartLinearMapMatrixEquiv (Iso.refl _) frame p j 0)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
    RingHom.comp_apply, mul_one]
  rfl

/-- The original parameter pin is exactly preservation of its actual
retained value by the same all-H chart change, on every coefficient algebra.
The rank-one reduction is the accepted module-pin theorem. -/
theorem parameter_pin_iff_values (s : S.signature.SortType)
    (p : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ A.str.carrier s)
    (q : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ B.str.carrier (i.onSort s)) :
    p ≫ H.onSort s = q ↔
    ∀ (K : Type u) [CommRing K] [Algebra R K],
      (specFreeChartChangeEquiv d e A B source target i H).val.app K s
        (fun j => algebraMap R K ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
          (freeChartLinearMapMatrixEquiv (Iso.refl _) (source s) p j 0))) =
      fun j => algebraMap R K ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
        (freeChartLinearMapMatrixEquiv (Iso.refl _) (target (i.onSort s)) q j 0)) := by
  have reading := polynomialCandidateParameterPin_iff_allAlgebraValues
    (source s) (target (i.onSort s)) (H.onSort s) p q
  constructor
  · intro h K _ _
    rw [change_value d e A B source target i H K s]
    have values := reading.1 h K
    rw [parameter_column (source s) p K, parameter_column (target (i.onSort s)) q K] at values
    exact values
  · intro h
    apply reading.2
    intro K _ _
    rw [parameter_column (source s) p K, parameter_column (target (i.onSort s)) q K]
    exact (change_value d e A B source target i H K s _).symm.trans (h K)

end SHIGURE.ConstrainedChanges.PolynomialCandidateChartMorphisms

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateFullObject
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open scoped Matrix

/-- The same parameter map supplied to the accepted full original object
constructor yields exactly that object's retained parameter on every algebra. -/
theorem parameterValue_allAlgebras {k R : Type u} [CommRing k] [CommRing R]
    (P : PolynomialDiagramSpec k)
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf)
    (frame : ∀ v s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
      (M v).str.carrier s)
    (parameter : ∀ p : P.Parameter, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
      (M (P.parameterVertex p)).str.carrier (P.parameterSort p))
    (p : P.Parameter) (K : Type u) [CommRing K] [Algebra R K] :
    (freeChartLinearMapMatrixEquiv (Iso.refl _)
      (frame (P.parameterVertex p) (P.parameterSort p)) (parameter p)).map
        ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
      (fun _ : Fin 1 => 1) =
      fun j => algebraMap R K (parameterValue (R := R) P M frame parameter p j) := by
  exact PolynomialCandidateChartMorphisms.parameter_column
    (frame (P.parameterVertex p) (P.parameterSort p)) (parameter p) K

end SHIGURE.ConstrainedChanges.PolynomialCandidateFullObject
