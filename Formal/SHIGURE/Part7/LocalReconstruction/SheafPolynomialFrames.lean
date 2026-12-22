import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeCharts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MvPolynomialCompositionDegree

/-! # Changes of affine frames for polynomial graph tables

## Implementation notes

The frame transition is defined on all test algebras by the two coordinate
bijections of Part 3. Its linearity follows from the two bases of the same
module of pulled-back sections. The comparison graph determines its
matrix by evaluating on coordinate vectors. At the generic tuple this is
the polynomial substitution formula in Theorem 22.2a(3). The cocycle law
and the degree estimate work with different indexing types on each
frame, including frames over the zero ring.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial

open MvPolynomial PolynomialRealizations

variable {R : Type u} [CommRing R] {ι κ τ : Type u}

/-- The degree of substitution is bounded by the product of the two
bounds. Neither of the two finite supports has to be fixed in advance. -/
theorem Graph.Bounded.comp {G : Graph R ι κ} {H : Graph R κ τ} {d e : ℕ}
    (hG : G.Bounded d) (hH : H.Bounded e) : (G.comp H).Bounded (e * d) := by
  apply (Graph.bounded_iff _ _).mpr
  intro j
  rw [Graph.polynomial_comp]
  exact totalDegree_bind_one_le_of_forall _ _ _ _
    ((H.bounded_iff e).mp hH j) ((G.bounded_iff d).mp hG)

/-- All the comparison polynomials have degree at most one, even if
the scalar ring is trivial or there are no input coordinates. -/
theorem LinearGraph.bounded_one [Finite ι] (L : LinearGraph R ι κ) :
    L.graph.Bounded 1 := by
  classical
  letI := Fintype.ofFinite ι
  apply (Graph.bounded_iff _ 1).mpr
  intro j
  rw [L.polynomial_eq]
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  rcases subsingleton_or_nontrivial R with h | h
  · letI := h
    rw [Subsingleton.elim (X i : MvPolynomial ι R) 0, totalDegree_zero]
    exact Nat.zero_le _
  · letI := h
    exact (totalDegree_X _).le

end SHIGURE.Reconstruction.Polynomial

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent
  ConstrainedChanges.PolynomialNaturalMaps MvPolynomial

noncomputable section

variable {X : Scheme.{u}} {E F : X.Modules}

/-- Coordinates of the given section module on an open set. This type
keeps synthesis of the same module structure local to one declaration. -/
abbrev SectionFrame (E : X.Modules) (U : X.Opens) (ι : Type u) :=
  Module.Basis ι Γ(X, U) (E.val.obj (op U))

section Frames

variable (qc : IsQuasiCoherentModule E) (U : X.affineOpens)
  {ι ι' : Type u} [Finite ι] [Finite ι']
  (b : SectionFrame E U.1 ι)
  (b' : SectionFrame E U.1 ι')

/-- Coordinates in the second frame expressed in the first one, at each scalar algebra. -/
def transition (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] :
    (ι' → S) ≃ (ι → S) :=
  (sheafAffineAlgebraPointEquiv E qc U b' S).symm.trans
    (sheafAffineAlgebraPointEquiv E qc U b S)

/-- Inverting this comparison interchanges the given frames. -/
theorem transition_symm (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] :
    (transition qc U b b' S).symm = transition qc U b' b S := rfl

/-- The same frame at the two endpoints gives the identity on the entire module of points. -/
theorem transition_self (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x : ι → S) :
    transition qc U b b S x = x :=
  (sheafAffineAlgebraPointEquiv E qc U b S).apply_symm_apply x

/-- Inverse coordinates take sums to sums in the original module of sections. -/
private theorem inverse_add (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x y : ι → S) :
    let e := sheafAffineAlgebraPointEquiv E qc U b S
    let v := modulePointTopEquiv E (sheafAffineAlgebraTest U S)
    v (e.symm (x + y)) = v (e.symm x) + v (e.symm y) := by
  letI := Fintype.ofFinite ι
  dsimp only
  rw [sheafAffineAlgebraPointEquiv_symm_top, sheafAffineAlgebraPointEquiv_symm_top,
    sheafAffineAlgebraPointEquiv_symm_top, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, map_add, add_smul]

/-- Inverse coordinates use the structural action of test scalars on sections. -/
private theorem inverse_smul (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (r : S) (x : ι → S) :
    let e := sheafAffineAlgebraPointEquiv E qc U b S
    let v := modulePointTopEquiv E (sheafAffineAlgebraTest U S)
    v (e.symm (r • x)) = (Scheme.ΓSpecIso (.of S)).inv r • v (e.symm x) := by
  letI := Fintype.ofFinite ι
  dsimp only
  rw [sheafAffineAlgebraPointEquiv_symm_top, sheafAffineAlgebraPointEquiv_symm_top,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]

/-- Expressed back in its old frame, a changed point gives the same input point. -/
private theorem transition_cancel (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x : ι' → S) :
    (sheafAffineAlgebraPointEquiv E qc U b S).symm (transition qc U b b' S x) =
      (sheafAffineAlgebraPointEquiv E qc U b' S).symm x :=
  Equiv.symm_apply_apply _ _

/-- Frame change is additive on every scalar algebra. -/
theorem transition_add (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x y : ι' → S) :
    transition qc U b b' S (x + y) =
      transition qc U b b' S x + transition qc U b b' S y := by
  apply (sheafAffineAlgebraPointEquiv E qc U b S).symm.injective
  apply (modulePointTopEquiv E (sheafAffineAlgebraTest U S)).injective
  rw [transition_cancel, inverse_add, inverse_add, transition_cancel, transition_cancel]

/-- The scalar equation is over the test algebra, with no flatness condition. -/
theorem transition_smul (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (r : S) (x : ι' → S) :
    transition qc U b b' S (r • x) = r • transition qc U b b' S x := by
  apply (sheafAffineAlgebraPointEquiv E qc U b S).symm.injective
  apply (modulePointTopEquiv E (sheafAffineAlgebraTest U S)).injective
  rw [transition_cancel, inverse_smul, inverse_smul, transition_cancel]

/-- Coordinate change is natural for all morphisms of scalar algebras. -/
theorem transition_natural {S T : Type u} [CommRing S] [CommRing T]
    [Algebra Γ(X, U.1) S] [Algebra Γ(X, U.1) T] (φ : S →ₐ[Γ(X, U.1)] T) (x : ι' → S) :
    φ ∘ transition qc U b b' S x = transition qc U b b' T (φ ∘ x) := by
  obtain ⟨z, rfl⟩ := (sheafAffineAlgebraPointEquiv E qc U b' S).surjective x
  unfold transition
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
    ← sheafAffineAlgebraPointEquiv_natural E qc U b φ z,
    ← sheafAffineAlgebraPointEquiv_natural E qc U b' φ z, Equiv.symm_apply_apply]

/-- The complete frame comparison as an actual linear graph. -/
def frame (qc : IsQuasiCoherentModule E) (U : X.affineOpens)
    {ι ι' : Type u} [Finite ι] [Finite ι']
    (b : SectionFrame E U.1 ι)
    (b' : SectionFrame E U.1 ι') :
    Polynomial.LinearGraph Γ(X, U.1) ι' ι where
  graph := Polynomial.Graph.read
    { app A _ _ := transition qc U b b' A
      naturality φ x j := congrFun (transition_natural qc U b b' φ x) j }
  add A x y := by
    simp only [Polynomial.Graph.app_read]
    exact transition_add qc U b b' A x y
  smul A r x := by
    simp only [Polynomial.Graph.app_read]
    exact transition_smul qc U b b' A r x

/-- The graph acts by the original coordinate bijection. -/
theorem frame_app (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x : ι' → S) :
    (frame qc U b b').graph.app S x = transition qc U b b' S x := by
  simp only [frame, Polynomial.Graph.app_read]

/-- The whole comparison graph of a repeated frame is the identity. -/
theorem frame_self :
    frame qc U b b = Polynomial.LinearGraph.identity Γ(X, U.1) ι := by
  apply Polynomial.LinearGraph.ext
  apply Polynomial.Graph.ext
  intro A x
  rw [frame_app, transition_self, Polynomial.LinearGraph.identity_graph,
    Polynomial.Graph.app_identity]

/-- On any triple of frames, the two-step transition agrees with the
direct transition on all scalar algebras. -/
theorem frame_comp {ι'' : Type u} [Finite ι'']
    (b'' : SectionFrame E U.1 ι'') :
    (frame qc U b' b'').comp (frame qc U b b') = frame qc U b b'' := by
  apply Polynomial.LinearGraph.ext
  apply Polynomial.Graph.ext
  intro A x
  rw [Polynomial.LinearGraph.comp_graph, Polynomial.Graph.app_comp, frame_app,
    frame_app, frame_app]
  simp only [transition, Equiv.trans_apply, Equiv.symm_apply_apply]

end Frames

namespace Graph

variable (G : Graph E F) (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
  (U : X.affineOpens) {ι ι' κ κ' : Type u} [Finite ι] [Finite ι'] [Finite κ] [Finite κ']
  (bE : SectionFrame E U.1 ι)
  (bF : SectionFrame F U.1 κ)
  (bE' : SectionFrame E U.1 ι')
  (bF' : SectionFrame F U.1 κ')

/-- Theorem 22.2a(3). Frame change precomposes by the input transition and
postcomposes by the inverse output transition on every finite part of the graph. -/
theorem chart_frame :
    G.chart qcE qcF U bE' bF' =
      ((frame qcE U bE bE').graph.comp (G.chart qcE qcF U bE bF)).comp
        (frame qcF U bF' bF).graph := by
  apply Polynomial.Graph.ext
  intro A x
  rw [Polynomial.Graph.app_comp, Polynomial.Graph.app_comp, frame_app, frame_app,
    chart_app, chart_app]
  simp only [transition, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Checking the high coefficients in just one of the two affine frames
gives the same answer as checking them in the other. This statement
requires no prior global bound on the operation. -/
theorem chart_bounded_frame_iff (d : ℕ) :
    (G.chart qcE qcF U bE' bF').Bounded d ↔
      (G.chart qcE qcF U bE bF).Bounded d := by
  constructor
  · intro h
    rw [G.chart_frame qcE qcF U bE' bF' bE bF]
    simpa only [one_mul, mul_one] using
      ((frame qcE U bE' bE).bounded_one.comp h).comp (frame qcF U bF bF').bounded_one
  · intro h
    rw [G.chart_frame qcE qcF U bE bF bE' bF']
    simpa only [one_mul, mul_one] using
      ((frame qcE U bE bE').bounded_one.comp h).comp (frame qcF U bF' bF).bounded_one

/-- At the generic tuple the same comparison reads as `p'(x) = Cₒ⁻¹ p(Cᵢ x)`.
Each transition polynomial is linear by `Polynomial.LinearGraph.polynomial_eq`. -/
theorem polynomial_frame (j : κ') :
    (G.chart qcE qcF U bE' bF').polynomial j =
      aeval (fun k => aeval (frame qcE U bE bE').graph.polynomial
        ((G.chart qcE qcF U bE bF).polynomial k))
        ((frame qcF U bF' bF).graph.polynomial j) := by
  rw [G.chart_frame qcE qcF U bE bF bE' bF', Polynomial.Graph.polynomial_comp]
  have e := funext ((frame qcE U bE bE').graph.polynomial_comp (G.chart qcE qcF U bE bF))
  rw [e]
  rfl

/-- A chosen free frame on an affine base identifies the entire bounded
graph family with independent free graphs on all scalar algebras. -/
def freeEquiv [IsAffine X] (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    {α β : Type u} [Finite α] [Finite β]
    (a : SectionFrame E ⊤ α)
    (b : SectionFrame F ⊤ β) (d : ℕ) :
    {K : Graph E F // K.Bounded d} ≃
      {W : Polynomial.Graph Γ(X, ⊤) α β // W.Bounded d} :=
  (boundedEquiv E F d).symm.trans
    ((freeChartOperationEquiv E F hE hF a b d).trans
      (Polynomial.Graph.boundedEquiv Γ(X, ⊤) α β d))

/-- The chart equivalence uses exactly the top affine chart of this graph. -/
theorem freeEquiv_chart [IsAffine X] (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) {α β : Type u} [Finite α] [Finite β]
    (a : SectionFrame E ⊤ α)
    (b : SectionFrame F ⊤ β) (d : ℕ) (h : G.Bounded d) :
    (freeEquiv E F hE hF a b d ⟨G, h⟩).val =
      G.chart hE.quasiCoherent hF.quasiCoherent ⟨⊤, isAffineOpen_top X⟩ a b := by
  apply Polynomial.Graph.ext
  intro S x
  rw [chart_app]
  let η := (boundedEquiv E F d).symm ⟨G, h⟩
  change (Polynomial.Graph.read (freeChartOperationEquiv E F hE hF a b d η).val).app S x = _
  rw [Polynomial.Graph.app_read]
  exact freeChartOperationEquiv_app E F hE hF a b d η S x

end Graph

end

end SHIGURE.Reconstruction.SheafPolynomial
