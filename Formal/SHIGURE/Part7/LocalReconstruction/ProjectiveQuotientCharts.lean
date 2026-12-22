import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientGraphs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Comparison with the polynomial quotient on every free frame

## Implementation notes

A frame can have its own rank. Its dual basis identifies symmetric generators
with polynomial variables. The ambient comparison transports the full ideal,
so membership, the quotient algebra, all test solutions and all finite graphs
agree with the free construction in Theorem 22.2a(3). A second frame acts by
conjugating the same quotient homomorphism.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open SymmetricAlgebra MvPolynomial

noncomputable section

variable {R : Type u} [CommRing R] {P Q U : Presentation R}

/-- A chosen trivialization, external to the primitive presentation. -/
structure Frame (P : Presentation R) where
  /-- Number of basis vectors in this trivialization. -/
  rank : ℕ
  /-- A basis of the original ambient module itself. -/
  basis : Module.Basis (Fin rank) R P.ambient

namespace Frame

variable (B : Frame P) (C : Frame Q) (D : Frame U)
  {S : Type u} [CommRing S] [Algebra R S]

/-- The symmetric algebra is the polynomial ring on the frame coordinates. -/
def ambient : Sym R P.ambient ≃ₐ[R] MvPolynomial (Fin B.rank) R :=
  equivMvPolynomial B.basis.dualBasis

/-- Every frame coordinate is exactly the corresponding polynomial variable. -/
theorem ambient_basis (i : Fin B.rank) :
    B.ambient (ι R _ (B.basis.dualBasis i)) = X i :=
  equivMvPolynomial_ι_apply _ _

/-- The original free presentation with the transported ideal. -/
def free : Equation.Presentation R :=
  ⟨B.rank, P.ideal.map B.ambient.toRingEquiv.toRingHom⟩

/-- The chart identifies all ambient evaluations, before passing to a quotient. -/
theorem aeval_ambient (x : P.Tuple S) :
    (aeval (fun i => x (B.basis.dualBasis i))).comp B.ambient.toAlgHom =
      SymmetricAlgebra.lift x := by
  apply SymmetricAlgebra.algHom_ext
  apply B.basis.dualBasis.ext
  intro i
  change aeval (fun j => x (B.basis.dualBasis j)) (B.ambient (ι R _ (B.basis.dualBasis i))) =
    SymmetricAlgebra.lift x (ι R _ (B.basis.dualBasis i))
  rw [ambient_basis, aeval_X, lift_ι_apply]

/-- Even rejections at arbitrary inputs are unchanged by passing to a frame. -/
theorem holds_iff (x : P.Tuple S) :
    B.free.Holds (fun i => x (B.basis.dualBasis i)) ↔ P.Holds x := by
  rw [Equation.Presentation.holds_iff, Presentation.holds_iff]
  change P.ideal.map B.ambient.toRingEquiv.toRingHom ≤
    RingHom.ker (aeval (R := R) fun i => x (B.basis.dualBasis i)) ↔ _
  rw [Ideal.map_le_iff_le_comap, ← B.aeval_ambient x]
  rfl

/-- The comparison respects the original finite membership tables on both sides. -/
theorem membership (A : CommAlgCat.{u} R) (x : P.Tuple A) :
    (Equation.Domain.read B.free).membership.value ⟨A, fun i => x (B.basis.dualBasis i)⟩ ↔
      (Domain.read P).membership.value ⟨A, x⟩ :=
  B.holds_iff x

/-- The ambient identification descends to the full coordinate quotients. -/
def coord : P.Coord ≃ₐ[R] B.free.Coord :=
  Ideal.quotientEquivAlg _ _ B.ambient rfl

/-- Every representative has its original image. -/
theorem coord_classOf (p : Sym R P.ambient) :
    B.coord (P.classOf p) = B.free.classOf (B.ambient p) := rfl

/-- Dual basis coordinates identify the two universal points. -/
theorem coord_basis (i : Fin B.rank) :
    B.coord (P.coord (B.basis.dualBasis i)) = B.free.classOf (X i) := by
  change B.coord (P.classOf (ι R _ (B.basis.dualBasis i))) = _
  rw [coord_classOf, ambient_basis]

/-- The free solutions are exactly the points of the projective presentation. -/
def points (S : Type u) [CommRing S] [Algebra R S] : P.Point S ≃ B.free.Point S :=
  (P.pointEquiv S).trans
    ((B.coord.arrowCongr (AlgEquiv.refl : S ≃ₐ[R] S)).trans (B.free.pointEquiv S).symm)

/-- Quotient evaluation in the two charts agrees on every class. -/
theorem ev_points (x : P.Point S) (p : P.Coord) :
    B.free.ev (B.points S x) (B.coord p) = P.ev x p := by
  change B.free.ev (B.free.pointOf ((P.ev x).comp B.coord.symm.toAlgHom)) (B.coord p) = _
  rw [Equation.Presentation.ev_pointOf]
  exact congrArg (P.ev x) (B.coord.symm_apply_apply p)

/-- In this frame the recovered solution records precisely the basis readings. -/
theorem points_val (x : P.Point S) (i : Fin B.rank) :
    (B.points S x).val i = x.val (B.basis.dualBasis i) := by
  rw [← B.free.ev_X, ← B.coord_basis, B.ev_points, P.ev_coord]

/-- Transport all finite graphs by the quotient identifications. -/
def graphs : Graph P Q ≃ Equation.Graph B.free C.free :=
  (Graph.equiv P Q).symm.trans
    ((C.coord.arrowCongr B.coord).trans (Equation.Graph.equiv B.free C.free))

/-- The free reconstruction is conjugation by the two coordinate isomorphisms. -/
theorem graphs_pull (G : Graph P Q) :
    (B.graphs C G).pull = C.coord.arrowCongr B.coord G.pull :=
  Equation.Graph.pull_read _

/-- The original table and the free table agree on every test point. -/
theorem graphs_app (G : Graph P Q) (x : P.Point S) :
    (B.graphs C G).app S (B.points S x) = C.points S (G.app S x) := by
  apply (C.free.pointEquiv S).injective
  change C.free.ev _ = C.free.ev _
  rw [Equation.Graph.ev_app, graphs_pull]
  apply AlgHom.ext
  intro q
  obtain ⟨p, rfl⟩ := C.coord.surjective q
  change B.free.ev (B.points S x) (B.coord (G.pull (C.coord.symm (C.coord p)))) = _
  rw [C.coord.symm_apply_apply, ev_points, ev_points, G.ev_app]
  rfl

/-- Every graph observation, including the negative ones, is unchanged. -/
theorem graphs_iff (G : Graph P Q) (A : CommAlgCat.{u} R) (x : P.Point A) (y : Q.Point A) :
    (B.graphs C G).table.graph A (B.points A x) (C.points A y) ↔ G.table.graph A x y := by
  rw [Equation.Graph.graph_iff, Graph.graph_iff, graphs_app, Equiv.apply_eq_iff_eq]

/-- Free relational composition recovers the projective composite. -/
theorem graphs_comp (G : Graph P Q) (H : Graph Q U) :
    B.graphs D (G.comp H) = (B.graphs C G).comp (C.graphs D H) := by
  apply Equation.Graph.ext
  intro A x
  obtain ⟨x, rfl⟩ := (B.points A).surjective x
  rw [graphs_app, Graph.app_comp, Equation.Graph.app_comp, graphs_app, graphs_app]

/-- All choices of input and output frame give the same intrinsic substitution. -/
theorem transition (B' : Frame P) (C' : Frame Q) (G : Graph P Q) :
    (B'.graphs C' G).pull =
      (C.coord.symm.trans C'.coord).arrowCongr (B.coord.symm.trans B'.coord)
        (B.graphs C G).pull := by
  rw [graphs_pull, graphs_pull]
  apply AlgHom.ext
  intro p
  change B'.coord (G.pull (C'.coord.symm p)) =
    B'.coord (B.coord.symm (B.coord (G.pull (C.coord.symm (C.coord (C'.coord.symm p))))))
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

end Frame

end

end SHIGURE.Reconstruction.ProjectiveEquation
