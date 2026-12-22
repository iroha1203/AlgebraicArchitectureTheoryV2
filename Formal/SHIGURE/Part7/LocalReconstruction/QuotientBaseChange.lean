import Formal.SHIGURE.Part7.LocalReconstruction.QuotientComposition
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientCoefficients
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientMaps

/-! # Naturality of reconstruction for equation subfunctors

## Implementation notes

Theorem 22.2a(3) has independent descriptions of scalar extension. The
semantic one tensors the actual quotient homomorphism. The local one
restricts every test algebra and keeps the resulting solution graph. We
compare them on the original classes, which generate over the new ring.
This also keeps a designated ambient operation, if present, separate from
the existential bound on the quotient classes.
-/

universe u

namespace SHIGURE.Reconstruction.Equation

open CategoryTheory MvPolynomial Polynomial.Graph

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {P Q U : Presentation R}

namespace Graph

/-- Restrict a local solution graph to tests over the new coefficient ring. -/
def change (G : Graph P Q) (φ : R →+* S) : Graph (P.change φ) (Q.change φ) where
  table := MapTable.read fun A x => (Q.testEquiv φ A).symm
    (G.app (restrictTest φ A) (P.testEquiv φ A x))
  naturality {A B} f x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    apply (Q.testEquiv φ B).injective
    rw [Q.testEquiv_push, Equiv.apply_symm_apply, Equiv.apply_symm_apply, P.testEquiv_push]
    exact G.naturality (restrictTestMap φ f) _

/-- Restriction acts pointwise through the canonical identification of test solutions. -/
theorem app_change (G : Graph P Q) (φ : R →+* S) (A : CommAlgCat.{u} S)
    (x : (P.change φ).Point A) :
    Q.testEquiv φ A ((G.change φ).app A x) =
      G.app (restrictTest φ A) (P.testEquiv φ A x) := by
  change Q.testEquiv φ A ((G.change φ).table.apply A x) = _
  rw [change, MapTable.apply_read, Equiv.apply_symm_apply]

/-- On any fixed test, evaluation of a restricted graph commutes with the
transport of each old quotient class. -/
theorem ev_app_change (G : Graph P Q) (φ : R →+* S) (A : CommAlgCat.{u} S)
    (x : (P.change φ).Point A) (q : Q.Coord) :
    (Q.change φ).ev ((G.change φ).app A x) (Q.mapCoord φ q) =
      (P.change φ).ev x (P.mapCoord φ (G.pull q)) := by
  rw [Q.ev_mapCoord φ A, G.app_change, P.ev_mapCoord φ A]
  exact DFunLike.congr_fun (G.ev_app (restrictTest φ A) (P.testEquiv φ A x)) q

/-- The generic tuple calculation intertwines the restricted graph and the
coefficient map on every class in the original coordinate algebra. -/
theorem pull_change_mapCoord (G : Graph P Q) (φ : R →+* S) (q : Q.Coord) :
    (G.change φ).pull (Q.mapCoord φ q) = P.mapCoord φ (G.pull q) := by
  exact (G.ev_app_change φ (CommAlgCat.of S (P.change φ).Coord)
    (P.change φ).universal q).trans (DFunLike.congr_fun (P.change φ).ev_universal _)

/-- Theorem 22.2a(3). The quotient arrow assembled from a restricted graph is
the scalar extension of the assembled quotient arrow, for every ring map. -/
theorem pull_change (G : Graph P Q) (φ : R →+* S) :
    (G.change φ).pull = Presentation.changeHom φ G.pull := by
  apply Presentation.changeHom_ext φ
  intro q
  rw [pull_change_mapCoord, Presentation.changeHom_mapCoord]

/-- A representative remains a representative after coefficient change. -/
theorem Represents.change {G : Graph P Q} {p : Fin Q.rank → MvPolynomial (Fin P.rank) R}
    (h : G.Represents p) (φ : R →+* S) :
    (G.change φ).Represents (fun j => MvPolynomial.map φ (p j)) := by
  intro j
  rw [← P.mapCoord_classOf, h, ← Q.mapCoord_X, G.pull_change_mapCoord]

/-- An existential degree bound on the quotient classes is preserved on restriction. -/
theorem HasBound.change {G : Graph P Q} {d : ℕ} (h : G.HasBound d) (φ : R →+* S) :
    (G.change φ).HasBound d := by
  obtain ⟨p, hp, hd⟩ := h
  refine ⟨_, hp.change φ, fun j => Finset.sup_le ?_⟩
  intro e he
  exact (le_totalDegree (support_map_subset φ (p j) he)).trans (hd j)

/-- A retained factorization remains a factorization of the same ambient operation
restricted to the new tests. -/
theorem Factors.change {G : Graph P Q} {F : Polynomial.Graph R (Fin P.rank) (Fin Q.rank)}
    (h : G.Factors F) (φ : R →+* S) : (G.change φ).Factors (F.change φ) := by
  rw [factors_iff] at h ⊢
  have e : (F.change φ).polynomial = fun j => MvPolynomial.map φ (F.polynomial j) :=
    funext (F.polynomial_change φ)
  rw [e]
  exact h.change φ

end Graph

/-- Scalar extension retains both the ambient graph and its restricted graph. -/
def Ambient.change (F : Ambient P Q) (φ : R →+* S) : Ambient (P.change φ) (Q.change φ) :=
  ⟨F.operation.change φ, F.restricted.change φ, F.factor.change φ⟩

/-- The semantic coefficient functor uses the tensor comparison of quotient algebras. -/
def Presentation.coefficients (φ : R →+* S) : Presentation R ⥤ Presentation S where
  obj P := P.change φ
  map f := Presentation.changeHom φ f
  map_id P := by
    apply Presentation.changeHom_ext φ
    intro q
    exact Presentation.changeHom_mapCoord φ (AlgHom.id R P.Coord) q
  map_comp {P Q U} f g := by
    apply Presentation.changeHom_ext φ
    intro q
    change Presentation.changeHom φ (f.comp g) (U.mapCoord φ q) =
      Presentation.changeHom φ f (Presentation.changeHom φ g (U.mapCoord φ q))
    rw [Presentation.changeHom_mapCoord, Presentation.changeHom_mapCoord,
      Presentation.changeHom_mapCoord, AlgHom.comp_apply]

/-- The local coefficient functor restricts the actual graphs, including noninvertible maps. -/
def Domain.coefficients (φ : R →+* S) : Domain R ⥤ Domain S where
  obj X := Domain.read (X.presentation.change φ)
  map G := Graph.change G φ
  map_id X := by
    apply (Graph.equiv (X.presentation.change φ) (X.presentation.change φ)).symm.injective
    change ((Graph.identity X.presentation).change φ).pull =
      (Graph.identity (X.presentation.change φ)).pull
    rw [Graph.pull_change, Graph.pull_identity, Graph.pull_identity]
    exact (Presentation.coefficients φ).map_id X.presentation
  map_comp {X Y Z} F G := by
    apply (Graph.equiv (X.presentation.change φ) (Z.presentation.change φ)).symm.injective
    change ((Graph.comp F G).change φ).pull =
      ((Graph.change F φ).comp (Graph.change G φ)).pull
    rw [Graph.pull_change, Graph.pull_comp, Graph.pull_comp, Graph.pull_change, Graph.pull_change]
    exact (Presentation.coefficients φ).map_comp (X := X.presentation)
      (Y := Y.presentation) (Z := Z.presentation) F.pull G.pull

/-- Both accepted and rejected membership observations are read at the corresponding
restricted test. This equality compares a single test with itself over two base rings. -/
theorem Domain.coefficients_membership (φ : R →+* S) (D : Domain R)
    (A : CommAlgCat.{u} S) (x : Fin D.presentation.rank → A) :
    ((Domain.coefficients φ).obj D).membership.value ⟨A, x⟩ ↔
      D.membership.value ⟨restrictTest φ A, x⟩ :=
  (D.presentation.holds_change_iff φ A x).trans (D.exactness (restrictTest φ A) x).symm

/-- Theorem 22.2a(3). The assembly square commutes on every object and arrow. -/
theorem coefficients_assembly (φ : R →+* S) :
    Domain.coefficients φ ⋙ assembly S = assembly R ⋙ Presentation.coefficients φ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y G
  exact Graph.pull_change G φ

/-- Theorem 22.2a(3). Reading is natural for the same arbitrary coefficient maps. -/
theorem reading_coefficients (φ : R →+* S) :
    reading R ⋙ Domain.coefficients φ = Presentation.coefficients φ ⋙ reading S := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro P Q f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (Graph.equiv (P.change φ) (Q.change φ)).symm.injective
  change ((Graph.read f).change φ).pull = (Graph.read (Presentation.changeHom φ f)).pull
  rw [Graph.pull_change, Graph.pull_read, Graph.pull_read]

end

end SHIGURE.Reconstruction.Equation
