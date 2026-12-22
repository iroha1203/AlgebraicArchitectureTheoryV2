import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientDegree
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientAmbient
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientMaps

/-! # Bounded representatives and designated ambient polynomials

## Implementation notes

The degree condition on quotient classes takes the image of the intrinsic
filtered submodule. For a specified ambient operation we test its actual
pullback of every linear form in the symmetric algebra itself. Each
condition agrees with the corresponding free version in every frame.
The chosen operation retains every polynomial coefficient in that frame.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open MvPolynomial SymmetricAlgebra

noncomputable section

variable {R : Type u} [CommRing R] {P Q : Presentation R}

/-- A class satisfies the bound if it admits some lift of the prescribed degree. -/
def Presentation.classes (P : Presentation R) (d : ℕ) : Submodule R P.Coord :=
  (P.bounded d).map P.classOf.toLinearMap

/-- An existential requirement on the quotient substitution alone. -/
def Graph.HasBound (G : Graph P Q) (d : ℕ) : Prop :=
  ∀ l, G.pull (Q.coord l) ∈ P.classes d

/-- Equivalently, each coordinate has a bounded representative on all solutions. -/
theorem Graph.hasBound_iff (G : Graph P Q) (d : ℕ) :
    G.HasBound d ↔ ∀ l, ∃ p, G.Represents l p ∧ p ∈ P.bounded d := by
  unfold HasBound
  exact forall_congr' fun l =>
    ⟨fun ⟨p, hp, he⟩ => ⟨p, (G.represents_iff l p).mpr he, hp⟩,
     fun ⟨p, he, hp⟩ => ⟨p, hp, (G.represents_iff l p).mp he⟩⟩

/-- The prescribed operation must satisfy its own bound before quotienting. -/
def Ambient.HasBound (F : Ambient P Q) (d : ℕ) : Prop :=
  ∀ l, ambientPull P Q F.operation (ι R _ l) ∈ P.bounded d

/-- The actual ambient polynomial is a representative of its restricted graph. -/
theorem Ambient.represents (F : Ambient P Q) (l : Module.Dual R Q.ambient) :
    F.restricted.Represents l (ambientPull P Q F.operation (ι R _ l)) := by
  rw [Graph.represents_iff]
  exact DFunLike.congr_fun ((F.restricted.factors_iff F.operation).mp F.factor).symm (ι R _ l)

/-- A retained bounded operation supplies a witness to the bound on classes. -/
theorem Ambient.HasBound.restrict {F : Ambient P Q} {d : ℕ} (h : F.HasBound d) :
    F.restricted.HasBound d :=
  (F.restricted.hasBound_iff d).mpr fun l => ⟨_, F.represents l, h l⟩

namespace Frame

variable (B : Frame P) (D : Frame Q)

/-- Representatives for the dual basis are exactly polynomial representatives
for all universal coordinates in the free construction. -/
theorem represents_iff (G : Graph P Q) (p : Fin D.rank → Sym R P.ambient) :
    (B.graphs D G).Represents (fun i => B.ambient (p i)) ↔
      ∀ i, G.Represents (D.basis.dualBasis i) (p i) := by
  rw [Equation.Graph.represents_iff]
  have eval (A : CommAlgCat.{u} R) (x : P.Point A) (i : Fin D.rank) :
      aeval (B.points A x).val (B.ambient (p i)) = SymmetricAlgebra.lift x.val (p i) := by
    rw [← B.free.ev_classOf, ← B.coord_classOf, B.ev_points, P.ev_classOf]
  constructor
  · intro h i A x
    have e := h A (B.points A x) i
    rwa [eval, B.graphs_app, D.points_val] at e
  · intro h A x i
    obtain ⟨x, rfl⟩ := (B.points A).surjective x
    rw [eval, B.graphs_app, D.points_val]
    exact h i A x

/-- The existential degree condition is the original one in every free frame. -/
theorem hasBound_iff (G : Graph P Q) (d : ℕ) :
    (B.graphs D G).HasBound d ↔ G.HasBound d := by
  constructor
  · rintro ⟨p, hp, hd⟩
    apply (D.test_basis (G.pull.toLinearMap.comp Q.coord) (P.classes d)).mpr
    let q (i : Fin D.rank) := B.ambient.symm (p i)
    have hr : (B.graphs D G).Represents (fun i => B.ambient (q i)) := by
      simpa only [q, AlgEquiv.apply_symm_apply] using hp
    intro i
    refine ⟨q i, (B.bounded_iff _ d).mpr ?_, ?_⟩
    · simpa only [q, AlgEquiv.apply_symm_apply] using hd i
    · exact (G.represents_iff _ _).mp ((B.represents_iff D G q).mp hr i)
  · intro h
    have e (i : Fin D.rank) := (G.hasBound_iff d).mp h (D.basis.dualBasis i)
    let p (i : Fin D.rank) := (e i).choose
    exact ⟨fun i => B.ambient (p i),
      (B.represents_iff D G p).mpr fun i => (e i).choose_spec.1,
      fun i => (B.bounded_iff _ d).mp (e i).choose_spec.2⟩

/-- Local polynomial readings for the specified operation on the entire
ambient space. These depend on the retained data, including off the solutions. -/
def polynomials (F : Ambient P Q) (i : Fin D.rank) : MvPolynomial (Fin B.rank) R :=
  B.ambient (ambientPull P Q F.operation (ι R _ (D.basis.dualBasis i)))

/-- The original free ambient graph with its own restriction and factorization. -/
def retained (F : Ambient P Q) : Equation.Ambient B.free D.free where
  operation := Polynomial.Graph.readPolynomial (B.polynomials D F)
  restricted := B.graphs D F.restricted
  factor := by
    rw [Equation.Graph.factors_iff, Polynomial.Graph.polynomial_readPolynomial]
    exact (B.represents_iff D F.restricted
      (fun i => ambientPull P Q F.operation (ι R _ (D.basis.dualBasis i)))).mpr
        (fun _ => F.represents _)

/-- All coefficients are recovered from the original tables in these frames. -/
theorem retained_polynomial (F : Ambient P Q) :
    (B.retained D F).operation.polynomial = B.polynomials D F :=
  Polynomial.Graph.polynomial_readPolynomial _

/-- The degree of the specified ambient map in the free chart tests
precisely the bound on the original ambient operation. -/
theorem retained_bound_iff (F : Ambient P Q) (d : ℕ) :
    (∀ i, ((B.retained D F).operation.polynomial i).totalDegree ≤ d) ↔ F.HasBound d := by
  rw [retained_polynomial]
  exact (forall_congr' fun i => (B.bounded_iff
    (ambientPull P Q F.operation (ι R _ (D.basis.dualBasis i))) d).symm).trans
      (D.test_basis ((ambientPull P Q F.operation).toLinearMap.comp (ι R _)) (P.bounded d)).symm

end Frame

end

end SHIGURE.Reconstruction.ProjectiveEquation
