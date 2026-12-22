import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientAlgebras
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientTests
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor

/-! # The category of projective equation tables and actual algebra-sheaf maps

## Implementation notes

The original ambient module and ideal are named object data. Semantic
arrows are all actual sheaf maps of the corresponding quotient algebras.
The other category retains finite membership tests and natural finite
graphs, with relational composition. We prove both inverse equations and
compare restriction of the tables to extension of the algebra maps.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R]

/-- Semantic comparison uses the full contravariant Hom of algebra sheaves. -/
instance presentationCategory : Category (Presentation R) where
  Hom P Q := Q.algebra ⟶ P.algebra
  id P := 𝟙 P.algebra
  comp f g := g ≫ f
  id_comp f := Category.comp_id f
  comp_id f := Category.id_comp f
  assoc f g h := (Category.assoc h g f).symm

/-- The independent equation domains have the natural finite graph tables as arrows. -/
instance domainCategory : Category (Domain R) where
  Hom X Y := Graph X.presentation Y.presentation
  id X := Graph.identity X.presentation
  comp G H := G.comp H
  id_comp G := Graph.ext fun A x => by rw [Graph.app_comp, Graph.app_identity]
  comp_id G := Graph.ext fun A x => by rw [Graph.app_comp, Graph.app_identity]
  assoc G H K := Graph.ext fun A x => by simp only [Graph.app_comp]

namespace Presentation

/-- Read a semantic arrow on the original coefficient quotient, in either direction. -/
def native (P Q : Presentation R) : (Q.Coord →ₐ[R] P.Coord) ≃ (P ⟶ Q) :=
  Affine.homs R Q.Coord P.Coord

/-- Identity comparisons fix all coordinate classes. -/
theorem native_id (P : Presentation R) : P.native P (AlgHom.id R P.Coord) = 𝟙 P :=
  Affine.homs_id R _

/-- Composition in the semantic category acts by substitution on functions. -/
theorem native_comp {P Q U : Presentation R}
    (f : Q.Coord →ₐ[R] P.Coord) (g : U.Coord →ₐ[R] Q.Coord) :
    P.native U (f.comp g) = P.native Q f ≫ Q.native U g :=
  Affine.homs_comp R _ _ g f

end Presentation

/-- Assemble all compatible observations by the actual sheaf map. -/
def assembly (R : Type u) [CommRing R] : Domain R ⥤ Presentation R where
  obj D := D.presentation
  map {D E} := Graph.algebraEquiv D.presentation E.presentation
  map_id D := Graph.algebra_id D.presentation
  map_comp G H := Graph.algebra_comp G H

/-- Both round trips of the original algebra-sheaf comparison hold on the whole Hom. -/
def fullyFaithful (R : Type u) [CommRing R] : (assembly R).FullyFaithful where
  preimage {X Y} := (Graph.algebraEquiv X.presentation Y.presentation).symm
  map_preimage {X Y} := (Graph.algebraEquiv X.presentation Y.presentation).apply_symm_apply
  preimage_map {X Y} := (Graph.algebraEquiv X.presentation Y.presentation).symm_apply_apply

/-- Recover all solution graphs from actual comparisons of quotient sheaves. -/
def reading (R : Type u) [CommRing R] : Presentation R ⥤ Domain R :=
  ReadingFunctor.reading (fullyFaithful R) Domain.read (fun _ => rfl)

/-- The semantic round trip recovers each actual morphism. -/
theorem reading_assembly (R : Type u) [CommRing R] :
    reading R ⋙ assembly R = 𝟭 (Presentation R) :=
  ReadingFunctor.reading_assembly (fullyFaithful R) Domain.read (fun _ => rfl)

/-- The table round trip recovers every declared equation and signed observation. -/
theorem assembly_reading (R : Type u) [CommRing R] :
    assembly R ⋙ reading R = 𝟭 (Domain R) :=
  ReadingFunctor.assembly_reading (fullyFaithful R) Domain.read (fun _ => rfl)
    Domain.read_presentation

/-- Assembly retains the original ambient module and the given ideal. -/
theorem assembly_obj (X : Domain R) : (assembly R).obj X = X.presentation := rfl

/-- The assembled sheaf morphism is the one defined by the pullback
evaluated at the universal point. -/
theorem assembly_map {X Y : Domain R} (G : X ⟶ Y) :
    (assembly R).map G =
      X.presentation.native Y.presentation (Graph.pull (P := X.presentation) (Q := Y.presentation) G) :=
  (Graph.algebraEquiv_apply (P := X.presentation) (Q := Y.presentation) G).trans
    (Affine.homs_apply _ _ _ _).symm

/-- Reading a sheaf map obtained from a ring homomorphism uses actual substitution. -/
theorem reading_native {P Q : Presentation R} (f : Q.Coord →ₐ[R] P.Coord) :
    (reading R).map (P.native Q f) = Graph.read f := by
  apply (fullyFaithful R).map_injective
  have e := ReadingFunctor.map (fullyFaithful R) Domain.read (fun _ => rfl) (P.native Q f)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  unfold reading
  rw [e, assembly_map]
  exact congrArg (P.native Q) (Graph.pull_read f).symm

/-- Theorem 22.2a(3) with the complete comparison classes on both sides. -/
def equivalence (R : Type u) [CommRing R] : Presentation R ≌ Domain R :=
  CategoryTheory.Equivalence.mk (reading R) (assembly R)
    (eqToIso (reading_assembly R).symm) (eqToIso (assembly_reading R))

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Genuine coefficient change of the original semantic substitutions. -/
def Presentation.coefficients : Presentation R ⥤ Presentation S where
  obj P := P.change S
  map {P Q} f := (P.change S).native (Q.change S)
    (Presentation.changeHom S ((P.native Q).symm f))
  map_id P := by
    rw [← P.native_id, Equiv.symm_apply_apply, ← Presentation.native_id]
    apply congrArg ((P.change S).native (P.change S))
    apply P.mapCoord_ext
    intro p
    exact Presentation.changeHom_mapCoord S (AlgHom.id R P.Coord) p
  map_comp {P Q U} f g := by
    obtain ⟨f, rfl⟩ := (P.native Q).surjective f
    obtain ⟨g, rfl⟩ := (Q.native U).surjective g
    rw [← Presentation.native_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, ← Presentation.native_comp]
    apply congrArg ((P.change S).native (U.change S))
    apply U.mapCoord_ext
    intro p
    simp only [Presentation.changeHom_mapCoord, AlgHom.comp_apply]

namespace Presentation

/-- Scalar extension retains the actual changed presentation as its object. -/
theorem coefficients_obj (P : Presentation R) : (coefficients S).obj P = P.change S := rfl

/-- Scalar extension of the sheaf map represented by a given substitution. -/
theorem coefficients_native {P Q : Presentation R} (f : Q.Coord →ₐ[R] P.Coord) :
    (coefficients S).map (P.native Q f) = (P.change S).native (Q.change S) (changeHom S f) :=
  congrArg (fun g => (P.change S).native (Q.change S) (changeHom S g))
    ((P.native Q).symm_apply_apply f)

end Presentation

/-- Local coefficient change uses exactly the restricted membership and graph tests. -/
def Domain.coefficients : Domain R ⥤ Domain S where
  obj X := Domain.read (X.presentation.change S)
  map G := G.change S
  map_id X := Graph.change_identity S X.presentation
  map_comp G H := Graph.change_comp S G H

/-- Scalar extension on the original class map is read directly from
the changed graph. -/
theorem assembly_change {X Y : Domain R} (G : X ⟶ Y) :
    (assembly S).map ((Domain.coefficients S).map G) =
      (X.presentation.change S).native (Y.presentation.change S)
        (Presentation.changeHom S (Graph.pull (P := X.presentation) (Q := Y.presentation) G)) := by
  rw [← Graph.pull_change]
  exact assembly_map ((Domain.coefficients S).map G)

/-- Assembly preserves the entire coefficient transport on arrows. -/
theorem coefficients_assembly :
    Domain.coefficients (R := R) S ⋙ assembly S =
      assembly R ⋙ Presentation.coefficients S := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y G
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.comp_map]
  rw [assembly_change, assembly_map]
  simp only [assembly_obj, Presentation.coefficients_native]

/-- The inverse functor reads every changed sheaf morphism as the restricted table. -/
theorem reading_coefficients :
    reading R ⋙ Domain.coefficients S = Presentation.coefficients S ⋙ reading S := by
  rw [← Functor.id_comp (Presentation.coefficients S ⋙ reading S), ← reading_assembly R,
    Functor.assoc, ← Functor.assoc (assembly R), ← coefficients_assembly, Functor.assoc,
    assembly_reading, Functor.comp_id]

end

end SHIGURE.Reconstruction.ProjectiveEquation
