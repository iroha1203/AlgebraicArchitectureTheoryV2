import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientPoints
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientGraphs
import Formal.SHIGURE.Part2.AffineBaseChange

/-! # Recovering ambient projective operations independently of their restrictions

## Implementation notes

The ambient readings of Theorem 22.2a(3) live on every actual tensor, even
outside the equation subfunctor. Their universal point lives over the whole
symmetric algebra. Its reconstruction detects arbitrary operations and
specializes on the original linear comparison tests to the dual linear map
on generators. Factoring through the equation graphs is a separate condition.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CategoryTheory SymmetricAlgebra
open scoped TensorProduct

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (P Q : Presentation R)

namespace Presentation

/-- All tests of the ambient module, with no equation imposed. -/
def evaluation (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] P.ambient ≃ (Sym R P.ambient →ₐ[R] S) :=
  (P.pair S).toEquiv.trans SymmetricAlgebra.lift

/-- Generator values are the intrinsic linear-coordinate pairing. -/
theorem evaluation_ι (x : S ⊗[R] P.ambient) (l : Module.Dual R P.ambient) :
    P.evaluation S x (ι R _ l) = P.pair S x l :=
  lift_ι_apply _ _

/-- Ambient evaluation extends the actual evaluation on solutions. -/
theorem evaluation_tensor (x : P.Point S) :
    P.evaluation S (P.tensor x) = (P.ev x).comp P.classOf := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change P.evaluation S (P.tensor x) (ι R _ l) = P.ev x (P.coord l)
  rw [evaluation_ι, pair_tensor, ev_coord]

/-- Pushing tensors corresponds to postcomposition on ambient evaluations. -/
theorem evaluation_push (f : S →ₐ[R] T) (x : S ⊗[R] P.ambient) :
    P.evaluation T (ProjectiveTests.push P.ambient f x) = f.comp (P.evaluation S x) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change P.evaluation T _ (ι R _ l) = f (P.evaluation S x (ι R _ l))
  rw [evaluation_ι, evaluation_ι, pair_push]
  rfl

/-- This tensor represents all ambient operations, independently of equations. -/
def genericTensor : Sym R P.ambient ⊗[R] P.ambient :=
  (P.evaluation _).symm (AlgHom.id R _)

/-- The generic ambient tensor is the identity substitution.
Simplification reduces generic evaluation to the identity algebra homomorphism. -/
@[simp] theorem evaluation_generic :
    P.evaluation _ P.genericTensor = AlgHom.id R _ :=
  (P.evaluation _).apply_symm_apply _

/-- Every test tensor comes from the ambient generic tensor. -/
theorem push_generic (x : S ⊗[R] P.ambient) :
    ProjectiveTests.push P.ambient (P.evaluation S x) P.genericTensor = x := by
  apply (P.evaluation S).injective
  rw [evaluation_push, evaluation_generic]
  rfl

end Presentation

/-- Assemble the retained ambient operation at its unrestricted generic tensor. -/
def ambientPull (F : ProjectiveTests.Graph P.ambient Q.ambient) :
    Sym R Q.ambient →ₐ[R] Sym R P.ambient :=
  Q.evaluation _ (F.app _ P.genericTensor)

/-- Every retained observation is evaluated by the assembled ambient substitution. -/
theorem ambient_eval (F : ProjectiveTests.Graph P.ambient Q.ambient) (x : S ⊗[R] P.ambient) :
    Q.evaluation S (F.app S x) = (P.evaluation S x).comp (ambientPull P Q F) := by
  have h := F.natural (P.evaluation S x) P.genericTensor
  rw [P.push_generic] at h
  rw [← h, Q.evaluation_push]
  rfl

/-- Compatibility of ambient substitutions with the tensor maps on the tests. -/
private theorem substitution_natural (k : Sym R Q.ambient →ₐ[R] Sym R P.ambient)
    {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : A ⊗[R] P.ambient) :
    ProjectiveTests.push Q.ambient f ((Q.evaluation A).symm ((P.evaluation A x).comp k)) =
      (Q.evaluation B).symm ((P.evaluation B (ProjectiveTests.push P.ambient f x)).comp k) := by
  apply (Q.evaluation B).injective
  rw [Q.evaluation_push, Equiv.apply_symm_apply, Equiv.apply_symm_apply, P.evaluation_push]
  rfl

/-- An arbitrary ambient substitution gives finite tests on all ambient tensors. -/
def readAmbient (k : Sym R Q.ambient →ₐ[R] Sym R P.ambient) :
    ProjectiveTests.Graph P.ambient Q.ambient :=
  ProjectiveTests.Graph.ofValues
    (fun A x => (Q.evaluation A).symm ((P.evaluation A x).comp k)) (substitution_natural P Q k)

/-- The target tensor is recovered with precisely the prescribed evaluation. -/
theorem readAmbient_eval (k : Sym R Q.ambient →ₐ[R] Sym R P.ambient)
    (x : S ⊗[R] P.ambient) :
    Q.evaluation S ((readAmbient P Q k).app S x) = (P.evaluation S x).comp k := by
  have h := ProjectiveTests.Graph.app_ofValues
    (fun A x => (Q.evaluation A).symm ((P.evaluation A x).comp k))
    (substitution_natural P Q k) (CommAlgCat.of R S) x
  exact (congrArg (Q.evaluation S) h).trans ((Q.evaluation S).apply_symm_apply _)

/-- Both round trips concern the full ambient operation. -/
def ambientEquiv :
    ProjectiveTests.Graph P.ambient Q.ambient ≃ (Sym R Q.ambient →ₐ[R] Sym R P.ambient) where
  toFun := ambientPull P Q
  invFun := readAmbient P Q
  left_inv F := by
    apply ProjectiveTests.Graph.ext
    intro A x
    apply (Q.evaluation A).injective
    rw [readAmbient_eval, ambient_eval]
  right_inv k := by
    rw [ambientPull, readAmbient_eval, P.evaluation_generic]
    rfl

/-- For an arbitrary linear comparison the ambient pullback acts by the
dual map on the symmetric generators. -/
theorem ambientPull_linear (k : P.ambient ⟶ Q.ambient) :
    ambientPull P Q (ProjectiveTests.LinearGraph.read k).graph =
      symmetricMap (Module.Dual R Q.ambient) k.hom.dualMap := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change Q.evaluation _ ((ProjectiveTests.LinearGraph.read k).graph.app _ P.genericTensor)
    (ι R _ l) = symmetricMap _ _ (ι R _ l)
  rw [ProjectiveTests.LinearGraph.read_app, Q.evaluation_ι, P.pair_map (Q := Q),
    LinearMap.comp_apply, ← P.evaluation_ι, P.evaluation_generic, symmetricMap_ι]
  rfl

namespace Graph

variable {P Q}

/-- Retain the original operation on *all* tensors and check its values only
on the solutions when relating it to the restricted operation. -/
def Factors (G : Graph P Q) (F : ProjectiveTests.Graph P.ambient Q.ambient) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (x : P.Point A),
    Q.tensor (G.app A x) = F.app A (P.tensor x)

/-- The relation on the two original tables is precisely the commuting square
between the ambient and quotient substitutions. -/
theorem factors_iff (G : Graph P Q) (F : ProjectiveTests.Graph P.ambient Q.ambient) :
    G.Factors F ↔ G.pull.comp Q.classOf = P.classOf.comp (ambientPull P Q F) := by
  constructor
  · intro h
    have e := congrArg (Q.evaluation P.Coord) (h (CommAlgCat.of R P.Coord) P.universal)
    change Q.evaluation P.Coord (Q.tensor G.generic) =
      Q.evaluation P.Coord (F.app P.Coord (P.tensor P.universal)) at e
    rw [Q.evaluation_tensor, ambient_eval, P.evaluation_tensor, P.ev_universal] at e
    exact e
  · intro e A x
    apply (Q.evaluation A).injective
    rw [Q.evaluation_tensor, ambient_eval, P.evaluation_tensor, G.ev_app,
      AlgHom.comp_assoc, e]
    rfl

/-- If a retained operation admits a restriction, that restriction is unique. -/
theorem Factors.unique {G H : Graph P Q} {F : ProjectiveTests.Graph P.ambient Q.ambient}
    (h : G.Factors F) (k : H.Factors F) : G = H :=
  ext fun A x => Q.tensor_injective ((h A x).trans (k A x).symm)

end Graph

end

end SHIGURE.Reconstruction.ProjectiveEquation
