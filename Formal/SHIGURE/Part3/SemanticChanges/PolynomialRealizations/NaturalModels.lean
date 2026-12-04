import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalStructures

/-! # Actual models of natural polynomial primitive structures

Required Laws are interpreted in Part I on every coefficient algebra. The
coefficient-algebra maps are actual model arrows. This definition does not
replace the subsequent task of extracting polynomial Law residuals.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory

/-- An independent natural structure satisfying the original Laws on every algebra. -/
def NaturalModel (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) :=
  {A : NaturalStructure R T.signature rank //
    ∀ (S : Type u) [CommRing S] [Algebra R S], T.Holds (A.toStructure S)}

namespace NaturalModel

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- Evaluate into the existing full category of models, with the same Laws. -/
def evaluate (A : NaturalModel R T rank) (S : Type u) [CommRing S] [Algebra R S] : Model T :=
  ⟨A.val.toStructure S, A.property S⟩

/-- Every algebra homomorphism supplies an actual arrow of the model category. -/
def map (A : NaturalModel R T rank) {S U : Type u}
    [CommRing S] [CommRing U] [Algebra R S] [Algebra R U] (f : S →ₐ[R] U) :
    evaluate A S ⟶ evaluate A U := ObjectProperty.homMk (A.val.structureMap f)

/-- Reading the constructed arrow recovers scalar coefficient transport. -/
@[simp] theorem map_apply (A : NaturalModel R T rank) {S U : Type u}
    [CommRing S] [CommRing U] [Algebra R S] [Algebra R U] (f : S →ₐ[R] U)
    (s : T.signature.SortType) (x : Fin (rank s) → S) (j : Fin (rank s)) :
    (NaturalModel.map A f).hom.onSort s x j = f (x j) := rfl

end NaturalModel

end SHIGURE.PolynomialRealizations
