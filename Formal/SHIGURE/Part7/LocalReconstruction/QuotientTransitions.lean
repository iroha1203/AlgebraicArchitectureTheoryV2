import Formal.SHIGURE.Part7.LocalReconstruction.QuotientCoefficients
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientComposition

/-! # Comparison maps on the classes of a named equation presentation

## Implementation notes

The comparison maps for Theorem 22.2a(3) are transports along literal
equalities of presentations. Their action on polynomials is the rank cast.
Using this calculation on representative classes gives both orientations
of the unit and composition comparison before considering functors.
-/

universe u

namespace SHIGURE.Reconstruction.Equation.Presentation

open CategoryTheory MvPolynomial

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Unit comparison of equation presentations, retaining the primitive ideal. -/
theorem change_id (P : Presentation R) : P.change (RingHom.id R) = P := by
  have e : MvPolynomial.map (RingHom.id R) = RingHom.id (MvPolynomial (Fin P.rank) R) := by
    apply RingHom.ext
    intro p
    rw [MvPolynomial.map_id, RingHom.id_apply]
  apply congrArg (fun I => (⟨P.rank, I⟩ : Presentation R))
  change P.ideal.map (MvPolynomial.map (RingHom.id R)) = P.ideal
  rw [e, Ideal.map_id]

/-- The ideal generated after two scalar extensions is the one for the composite. -/
theorem change_comp (P : Presentation R) (φ : R →+* S) (ψ : S →+* T) :
    (P.change φ).change ψ = P.change (ψ.comp φ) := by
  have e : (MvPolynomial.map (σ := Fin P.rank) ψ).comp (MvPolynomial.map φ) =
      MvPolynomial.map (ψ.comp φ) := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, MvPolynomial.map_map]
  apply congrArg (fun I => (⟨P.rank, I⟩ : Presentation T))
  change (P.ideal.map (MvPolynomial.map φ)).map (MvPolynomial.map ψ) =
    P.ideal.map (MvPolynomial.map (ψ.comp φ))
  rw [Ideal.map_map, e]

/-- The transport on quotient classes induced by equality of the named presentations. -/
def transition {P Q : Presentation R} (h : P = Q) : Q.Coord →ₐ[R] P.Coord := eqToHom h

/-- If the rank is unchanged, comparison preserves the class of each named polynomial. -/
theorem transition_classOf {P Q : Presentation R} (h : P = Q)
    (p : MvPolynomial (Fin Q.rank) R) :
    transition h (Q.classOf p) =
      P.classOf (cast (congrArg (fun A : Presentation R => MvPolynomial (Fin A.rank) R) h.symm) p) := by
  cases h
  rfl

/-- Two images represented by equal polynomials on the same rank correspond
under both comparison maps. The equality of presentations, the source, the
two maps and the representatives are all independent parameters. -/
theorem transition_images {n : ℕ} {I J : Ideal (MvPolynomial (Fin n) R)}
    (h : (⟨n, I⟩ : Presentation R) = ⟨n, J⟩) {A : Type u}
    (f : A → (⟨n, I⟩ : Presentation R).Coord) (g : A → (⟨n, J⟩ : Presentation R).Coord)
    (a : A) (p q : MvPolynomial (Fin n) R)
    (hp : f a = (⟨n, I⟩ : Presentation R).classOf p)
    (hq : g a = (⟨n, J⟩ : Presentation R).classOf q) (e : p = q) :
    transition h (g a) = f a ∧ transition h.symm (f a) = g a := by
  have hij : I = J := (Presentation.mk.inj h).2 |> eq_of_heq
  subst J
  subst q
  rw [hp, hq]
  exact ⟨rfl, rfl⟩

/-- Both orientations of the unit comparison are computed on all original classes. -/
theorem transition_id (P : Presentation R) (h : P.change (RingHom.id R) = P) (p : P.Coord) :
    transition h p = P.mapCoord (RingHom.id R) p ∧
      transition h.symm (P.mapCoord (RingHom.id R) p) = p := by
  obtain ⟨q, rfl⟩ := P.classOf_surjective p
  exact transition_images (n := P.rank) (I := (P.change (RingHom.id R)).ideal)
    (J := P.ideal) h (P.mapCoord (RingHom.id R)) id (P.classOf q)
    (MvPolynomial.map (RingHom.id R) q) q (P.mapCoord_classOf _ q) rfl
    (MvPolynomial.map_id q)

/-- A representative for the first image gives one for the next by ordinary
coefficient change. The computation uses no identification of two quotients. -/
theorem mapCoord_image (P : Presentation R) (φ : R →+* S)
    {p : P.Coord} {q : MvPolynomial (Fin P.rank) R} (e : p = P.classOf q) :
    P.mapCoord φ p = (P.change φ).classOf (MvPolynomial.map φ q) :=
  (congrArg (P.mapCoord φ) e).trans (P.mapCoord_classOf φ q)

/-- Both orientations of any composition comparison act as the iterated coefficient map. -/
theorem transition_comp (P : Presentation R) (φ : R →+* S) (ψ : S →+* T)
    (h : (P.change φ).change ψ = P.change (ψ.comp φ)) (p : P.Coord) :
    transition h (P.mapCoord (ψ.comp φ) p) = (P.change φ).mapCoord ψ (P.mapCoord φ p) ∧
      transition h.symm ((P.change φ).mapCoord ψ (P.mapCoord φ p)) =
        P.mapCoord (ψ.comp φ) p := by
  obtain ⟨q, rfl⟩ := P.classOf_surjective p
  exact transition_images (n := P.rank) (I := ((P.change φ).change ψ).ideal)
    (J := (P.change (ψ.comp φ)).ideal) h
    (fun a => (P.change φ).mapCoord ψ (P.mapCoord φ a))
    (P.mapCoord (ψ.comp φ)) (P.classOf q)
    (MvPolynomial.map ψ (MvPolynomial.map φ q)) (MvPolynomial.map (ψ.comp φ) q)
    ((P.change φ).mapCoord_image ψ (P.mapCoord_classOf φ q))
    (P.mapCoord_classOf (ψ.comp φ) q) (MvPolynomial.map_map φ ψ q)

end

end SHIGURE.Reconstruction.Equation.Presentation
