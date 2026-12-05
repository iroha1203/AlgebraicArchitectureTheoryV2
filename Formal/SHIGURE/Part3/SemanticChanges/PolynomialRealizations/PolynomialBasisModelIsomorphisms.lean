import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisConjugation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels

/-! # Actual structure isomorphisms and Law transport under basis change -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R : Type u} [CommRing R] {sig : Signature.{u}} {m : sig.SortType → ℕ}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The original structure maps to its conjugate by the inverse basis on every sort. -/
def NaturalStructure.changeBasisMap (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (S : Type u) [CommRing S] [Algebra R S] :
    StructureMap (A.toStructure S) ((A.changeBasis G).toStructure S) where
  onSort := G⁻¹.natural.app S
  total_comm f xs := by
    rw [changeBasis_total]
    have h : (xs.map (G⁻¹.natural.app S)).map (G.natural.app S) = xs := by
      apply Assignment.ext
      intro s i
      exact PolynomialBasisFamily.apply_inverse G S s (xs i)
    rw [h]
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p
  quantity_comm q xs := by
    rw [changeBasis_quantity]
    have h : (xs.map (G⁻¹.natural.app S)).map (G.natural.app S) = xs := by
      apply Assignment.ext
      intro s i
      exact PolynomialBasisFamily.apply_inverse G S s (xs i)
    rw [h]

/-- The forward basis map is the inverse actual structure-preserving arrow. -/
def NaturalStructure.changeBasisInverse (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (S : Type u) [CommRing S] [Algebra R S] :
    StructureMap ((A.changeBasis G).toStructure S) (A.toStructure S) where
  onSort := G.natural.app S
  total_comm f xs := by
    rw [changeBasis_total, PolynomialBasisFamily.apply_inverse]
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p
  quantity_comm q xs := by
    rw [changeBasis_quantity, PolynomialBasisFamily.apply_inverse]

/-- Every algebra sees an isomorphism in the original Part I structure category. -/
def NaturalStructure.changeBasisIso (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (S : Type u) [CommRing S] [Algebra R S] :
    A.toStructure S ≅ (A.changeBasis G).toStructure S where
  hom := A.changeBasisMap G S
  inv := A.changeBasisInverse G S
  hom_inv_id := by
    apply StructureMap.ext
    intro s x
    exact PolynomialBasisFamily.apply_inverse G S s x
  inv_hom_id := by
    apply StructureMap.ext
    intro s x
    exact PolynomialBasisFamily.inverse_apply G S s x

/-- All original Laws follow from the actual structure isomorphism, with no new premise. -/
def NaturalModel.changeBasis {T : Theory.{u}} [IsEmpty T.signature.Rel]
    [IsEmpty T.signature.Partial] {m : T.signature.SortType → ℕ}
    (A : NaturalModel R T m) (G : PolynomialBasisFamily R m) : NaturalModel R T m :=
  ⟨A.val.changeBasis G, fun S _ _ l =>
    Structure.law_holds_of_iso (A.val.changeBasisIso G S) (A.property S l)⟩

/-- The changed actual model retains the conjugated original primitive structure. -/
@[simp] theorem NaturalModel.changeBasis_evaluate_obj {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {m : T.signature.SortType → ℕ}
    (A : NaturalModel R T m) (G : PolynomialBasisFamily R m)
    (S : Type u) [CommRing S] [Algebra R S] :
    ((A.changeBasis G).evaluate S).obj = (A.val.changeBasis G).toStructure S := rfl

end SHIGURE.PolynomialRealizations
