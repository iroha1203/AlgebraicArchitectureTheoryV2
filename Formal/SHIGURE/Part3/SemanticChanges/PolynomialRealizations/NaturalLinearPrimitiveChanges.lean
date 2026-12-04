import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearStateFamilies
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps

/-! # All-algebra primitive preservation for independent linear state families

The semantic predicate uses the actual Part I primitive equations at every
coefficient algebra. It mentions neither state matrices nor residuals. The
resulting model arrows are constructed from those original equations.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory SemanticChanges

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)

/-- Original primitive preservation on every coefficient algebra, before coefficients are read. -/
def LinearPreservesAll (H : NaturalLinearStateFamily R i.onSort m n) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S],
    PrimitivePreserves i (A.evaluate S) (B.evaluate S) (H.app S)

/-- Independent natural linear changes satisfying all actual primitive equations. -/
def NaturalLinearPrimitiveChange :=
  {H : NaturalLinearStateFamily R i.onSort m n // LinearPreservesAll i A B H}

variable {i A B}

/-- Construct the actual Part I model arrow at each coefficient algebra. -/
def NaturalLinearPrimitiveChange.toModelHom (H : NaturalLinearPrimitiveChange i A B)
    (S : Type u) [CommRing S] [Algebra R S] :
    A.evaluate S ⟶ i.pullback.obj (B.evaluate S) := (H.property S).toModelHom

/-- Recovering the model arrow retains the original independent linear family pointwise. -/
@[simp] theorem NaturalLinearPrimitiveChange.toModelHom_apply
    (H : NaturalLinearPrimitiveChange i A B) (S : Type u) [CommRing S] [Algebra R S]
    (s : T₀.signature.SortType) (x : Fin (m s) → S) :
    (H.toModelHom S).hom.onSort s x = H.val.app S s x := rfl

end SHIGURE.PolynomialRealizations
