import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisFamilies

/-! # Conjugating the original all-algebra primitive functions by bases -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {sig : Signature.{u}} {m : sig.SortType → ℕ}

namespace PolynomialBasisFamily

/-- Apply a basis map independently at every typed input position. -/
def inputMap (G : PolynomialBasisFamily R m) (Γ : List sig.SortType)
    (S : Type u) [CommRing S] [Algebra R S] (x : InputCoordinate m Γ → S) :
    InputCoordinate m Γ → S :=
  fun p => G.natural.app S p.1.1 (fun j => x ⟨p.1, j⟩) p.2

/-- Typed coordinate changes commute with all coefficient-algebra homomorphisms. -/
theorem inputMap_naturality (G : PolynomialBasisFamily R m) (Γ : List sig.SortType)
    {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (x : InputCoordinate m Γ → S) :
    f ∘ G.inputMap Γ S x = G.inputMap Γ T (f ∘ x) := by
  funext p
  exact G.natural.app_naturality f p.1.1 (fun j => x ⟨p.1, j⟩) p.2

/-- On typed assignments, the coordinate map is the original componentwise basis map. -/
theorem inputMap_assignment (G : PolynomialBasisFamily R m) (Γ : List sig.SortType)
    (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) Γ) :
    G.inputMap Γ S (assignmentCoordinatesEquiv m S Γ xs) =
      assignmentCoordinatesEquiv m S Γ (xs.map (G.natural.app S)) := rfl

/-- Conjugate an independent primitive by its input and output bases. -/
def conjugatePrimitive (G : PolynomialBasisFamily R m) (Γ : List sig.SortType)
    (s : sig.SortType)
    (p : NaturalMap R (InputCoordinate m Γ) (ULift.{u} (Fin (m s)))) :
    NaturalMap R (InputCoordinate m Γ) (ULift.{u} (Fin (m s))) where
  app S _ _ x j :=
    G⁻¹.natural.app S s (fun k => p.app S (G.inputMap Γ S x) ⟨k⟩) j.down
  naturality {S T} _ _ _ _ f x j := by
    rw [G⁻¹.natural.app_naturality]
    apply congrArg (fun y => G⁻¹.natural.app T s y j.down)
    funext k
    change f (p.app S (G.inputMap Γ S x) ⟨k⟩) = _
    rw [p.naturality, inputMap_naturality]

end PolynomialBasisFamily

/-- All original total and quantity primitives change basis on every algebra. -/
def NaturalStructure.changeBasis (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) : NaturalStructure R sig m where
  total f := G.conjugatePrimitive (sig.totalArity f).inputs (sig.totalArity f).output (A.total f)
  quantity q :=
    G.conjugatePrimitive (sig.quantityArity q).inputs (sig.quantityArity q).output (A.quantity q)

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The actual total operation is conjugated by the original native carrier maps. -/
@[simp] theorem NaturalStructure.changeBasis_total (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (S : Type u) [CommRing S] [Algebra R S]
    (f : sig.Total) (xs : Assignment (fun s => Fin (m s) → S) (sig.totalArity f).inputs) :
    ((A.changeBasis G).toStructure S).total f xs =
      G⁻¹.natural.app S (sig.totalArity f).output
        ((A.toStructure S).total f (xs.map (G.natural.app S))) := rfl

/-- Quantities use the same input and output basis convention as total operations. -/
@[simp] theorem NaturalStructure.changeBasis_quantity (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (S : Type u) [CommRing S] [Algebra R S]
    (q : sig.Quantity) (xs : Assignment (fun s => Fin (m s) → S) (sig.quantityArity q).inputs) :
    ((A.changeBasis G).toStructure S).quantity q xs =
      G⁻¹.natural.app S (sig.quantityArity q).output
        ((A.toStructure S).quantity q (xs.map (G.natural.app S))) := rfl

end SHIGURE.PolynomialRealizations
