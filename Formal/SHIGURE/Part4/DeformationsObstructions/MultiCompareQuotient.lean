import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCompareSet

/-! # The quotient comparison of Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι]
open scoped DualNumber
variable {κ : Type u} [Fintype κ] (U : Generators k A κ)
  (u v w : Tangent S) (a b d : Tangent U)
  (h : direction S u = direction U a) (j : direction S v = direction U b)
  (l : direction S w = direction U d)

/-- The comparison of Lemma C.1 descends to the quotient by the
indeterminacy without choosing any corrections. -/
def compareQuotient (h : direction S u = direction U a)
    (j : direction S v = direction U b) (l : direction S w = direction U d) :
    (Obstruction S ⧸ ambiguity S u v w) ≃ₗ[k] (Obstruction U ⧸ ambiguity U a b d) :=
  Submodule.Quotient.equiv _ _ ((Based.compare U S).restrictScalars k)
    (compare_ambiguity S U u v w a b d h j l)

include h j l in
/-- Any choices on the two sides give corresponding final classes. -/
theorem compare_final (c : Corrections S u v w) (e : Corrections U a b d) :
    compareQuotient S U u v w a b d h j l (finalClass S u v w c) =
      finalClass U a b d e := by
  change (ambiguity U a b d).mkQ (Based.compare U S (classOf S c.residual)) = _
  apply (mem_attainable U a b d e _).mp
  rw [← compare_set S U u v w a b d h j l]
  exact ⟨_,⟨c,rfl⟩,rfl⟩

end SHIGURE.Mixed
