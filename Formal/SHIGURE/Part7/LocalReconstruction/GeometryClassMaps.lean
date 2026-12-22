import Formal.SHIGURE.Part7.LocalReconstruction.GeometryClassRecovery

/-! # Pointwise recovery at the endpoints of a local class (Example 22.2b)

## Implementation notes

Keep the class as quotient data on the local side. Its principal map
is recovered by erasing the presentation and interpreting the comparison
graphs between the two assembled objects. For a class read from an
original comparison this map has two endpoint transports, even though
the objects are recovered strictly.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- For the quotient in Example 22.2b, the principal graph of a class determines
its assembled comparison at the two recovered endpoints. The endpoint equalities
come from the object tables of the given presentation. -/
theorem ChoiceTables.erase_classes_read {C : Type u} [Category.{v} C]
    (Q : ChoiceTables C) (P : TablePresentation C) {X Y : C} (f : X ⟶ Y)
    (c : (Q.tables P).Arrows (P.read X) (P.read Y))
    (h : (Q.tables P).erase (P.read X) (P.read Y) c = P.homEquiv X Y f) :
    Q.native.erase _ _ (Q.classes P (P.read X) (P.read Y) c) =
      eqToHom (P.realize_read X) ≫ f ≫ eqToHom (P.realize_read Y).symm := by
  rw [Q.erase_classes, h]
  exact ReadingFunctor.map P.fullyFaithful P.read P.realize_read f

/-- On the actual quotient isomorphism the erased comparison is the
original morphism transported along the two object recovery equalities. -/
theorem ChoiceTables.assemble_read_class {C : Type u} [Category.{v} C]
    (Q : ChoiceTables C) (P : TablePresentation C) {X Y : C} (f : X ⟶ Y) :
    Q.native.erase _ _
      (Q.classes P (P.read X) (P.read Y) (Q.classEquiv P X Y f)) =
        eqToHom (P.realize_read X) ≫ f ≫ eqToHom (P.realize_read Y).symm :=
  Q.erase_classes_read P f _ ((Q.class_iff P X Y f _).2 rfl)

namespace ChoiceTables

variable {C : Type u} [Category.{v} C] (Q : ChoiceTables C) (P : TablePresentation C)
  {X Y Z : P.Object}

/-- Reconstruct the principal comparison of a class by reading its local graphs. -/
def principal (X Y : P.Object) :
    (Q.tables P).Arrows X Y ≃ (P.realize X ⟶ P.realize Y) :=
  ((Q.tables P).erase X Y).trans (P.comparisons X Y).assemble

/-- Recovering the class first and then erasing gives the same comparison. -/
theorem principal_eq (a : (Q.tables P).Arrows X Y) :
    Q.principal P X Y a = Q.native.erase _ _ (Q.classes P X Y a) :=
  (Q.erase_classes P X Y a).symm

/-- The comparison recovered from the identity class is diagonal. -/
theorem principal_identity (X : P.Object) :
    Q.principal P X X ((Q.tables P).identity X) = 𝟙 (P.realize X) := by
  rw [principal_eq, classes_identity, Choices.erase_identity]

/-- Multiplication of local classes gives composition of the recovered comparisons. -/
theorem principal_multiply (a : (Q.tables P).Arrows X Y) (b : (Q.tables P).Arrows Y Z) :
    Q.principal P X Z ((Q.tables P).multiply a b) =
      Q.principal P X Y a ≫ Q.principal P Y Z b := by
  rw [principal_eq, classes_multiply, Choices.erase_multiply, principal_eq, principal_eq]

variable {A B D : C}

/-- The local representative of the identity gives the identity class. -/
theorem classEquiv_identity (A : C) :
    Q.classEquiv P A A (𝟙 A) = (Q.tables P).identity (P.read A) := by
  apply (Q.tables P).erase _ _ |>.injective
  rw [Choices.erase_identity, (Q.class_iff P A A (𝟙 A) _).mpr rfl]
  exact (Cat.equivOfIso P.iso).functor.map_id A

/-- Recovering a composite on Hom sets agrees with the actual quotient product. -/
theorem classEquiv_comp (f : A ⟶ B) (g : B ⟶ D) :
    Q.classEquiv P A D (f ≫ g) =
      (Q.tables P).multiply (Q.classEquiv P A B f) (Q.classEquiv P B D g) := by
  apply (Q.tables P).erase _ _ |>.injective
  rw [Choices.erase_multiply, (Q.class_iff P A D (f ≫ g) _).mpr rfl,
    (Q.class_iff P A B f _).mpr rfl, (Q.class_iff P B D g _).mpr rfl]
  exact (Cat.equivOfIso P.iso).functor.map_comp f g

end ChoiceTables

end SHIGURE.Reconstruction.Geometry
