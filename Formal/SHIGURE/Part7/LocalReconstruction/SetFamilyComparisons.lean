import Formal.SHIGURE.Part7.LocalReconstruction.FamilyComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.TotalReading

/-! # The comparisons of Chapter 7 on translated set models (§22.2)

## Implementation notes

The two coefficient families use the same base category. Coefficient
maps are identities in this realization, while the theory action need
not be an identity. We identify the local action with the one evaluated
by the translated terms and formulas, and compare the actual unit and
composition isomorphisms, including the transports in the total category.
-/

noncomputable section
universe b h u v j i

namespace SHIGURE.Reconstruction.Translated

open CategoryTheory Opposite SemanticChanges

section Whiskering

/-- Whiskering an equality comparison on either side gives the same
transport as soon as the two target functors agree. -/
theorem whisker_eq {C D L M : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} L] [Category.{v} M]
    (a : L ⥤ C) (d : M ⥤ D) {F G : C ⥤ D} {H K : L ⥤ M}
    (e : F = G) (f : H = K) (p : a ⋙ G = K ⋙ d) :
    HEq (Functor.isoWhiskerLeft a (eqToIso e))
      (Functor.isoWhiskerRight (eqToIso f) d) := by
  subst F H
  rw [eqToIso_refl, eqToIso_refl, Functor.isoWhiskerLeft_refl,
    Functor.isoWhiskerRight_refl, p]

end Whiskering

variable (B : Type b) [Category.{h} B]

/-- The set realization of the local categories keeps the coefficient parameter. -/
def family : CoefficientTheoryFamily B Theory.{u} :=
  constantCoefficientFamily B (semantics.{u}).toPseudoFunctor'

/-- The categories and readings used at each entry of the two families. -/
def entry (R : B) (X : Theory.{u}) :
    Cat.of ((setCoefficientFamily B).fiber R X) ≅ Cat.of ((family B).fiber R X) :=
  LocalModel.modelIso X

variable {X Y Z : Theory.{u}}

/-- The local action obtained from Setting 7.1 is precisely translation
of the primitive tests, including tests of the domains of partial maps. -/
theorem family_pull (R : B) (f : X ⟶ Y) :
    Family.pull (setCoefficientFamily B) (L := (family B).fiber) (entry B) R f =
      pullback f := (pullback_eq f).symm

/-- Changing the coefficient has no effect on the set tables or their maps. -/
theorem family_change {R S : B} (a : R ⟶ S) (X : Theory.{u}) :
    Family.change (setCoefficientFamily B) (L := (family B).fiber) (entry B) a X =
      𝟭 (LocalModel X) := ReadingTransport.transport_id (LocalModel.modelIso X)

/-- Chapter 7's unit acts by the translation of the identity interpretation. -/
theorem family_unit (R : B) (X : Theory.{u}) :
    (family B).theoryUnit R X = eqToIso (pullback_id X).symm :=
  TheoryRows.natIso_transport_symm (semantics.map_id (op X))

/-- Chapter 7's compositor acts by the computed substitution on the tables. -/
theorem family_composition (R : B) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (family B).theoryComposition R f g = eqToIso (pullback_comp f g).symm :=
  TheoryRows.natIso_transport_symm (semantics.map_comp g.op f.op)

/-- The two theory units agree on assembly, including their target transport. -/
theorem unit_assembly (R : B) (X : Theory.{u}) :
    HEq (Functor.isoWhiskerLeft (LocalModel.assembly X)
      ((setCoefficientFamily B).theoryUnit R X))
      (Functor.isoWhiskerRight ((family B).theoryUnit R X) (LocalModel.assembly X)) := by
  have h : (setCoefficientFamily B).theoryUnit R X =
      eqToIso (Theory.modelPullback_id X).symm :=
    TheoryRows.natIso_transport_symm (Theory.modelSemantics.map_id (op X))
  rw [h, family_unit]
  exact whisker_eq _ _ _ _ (assembly_square (𝟙 X)).symm

/-- The state component of composition uses exactly the native comparison. -/
theorem composition_assembly (R : B) (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq (Functor.isoWhiskerLeft (LocalModel.assembly Z)
      ((setCoefficientFamily B).theoryComposition R f g))
      (Functor.isoWhiskerRight ((family B).theoryComposition R f g)
        (LocalModel.assembly X)) := by
  have h : (setCoefficientFamily B).theoryComposition R f g =
      eqToIso (Theory.modelPullback_comp f g).symm :=
    TheoryRows.natIso_transport_symm (Theory.modelSemantics.map_comp g.op f.op)
  rw [h, family_composition]
  exact whisker_eq _ _ _ _ (assembly_square (f ≫ g)).symm

/-- In any constant family the interchange is the identity on the given pullback. -/
private theorem constant_interchange {J : Type j} [Category.{i} J]
    (D : TheorySemantics.{j,i,v,u} J) {R S : B} (a : R ⟶ S) {P Q : J} (f : P ⟶ Q) :
    (constantCoefficientFamily B D).interchange a f =
      eqToIso (rfl : (D.map f.op.toLoc).toFunctor ⋙ 𝟭 _ =
        𝟭 _ ⋙ (D.map f.op.toLoc).toFunctor) := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  change 𝟙 ((D.map f.op.toLoc).toFunctor.obj A) ≫ 𝟙 _ = _
  simp

/-- Coefficient change across a translation uses the same comparison even
for a nontrivial theory arrow. -/
theorem interchange_assembly {R S : B} (a : R ⟶ S) (f : X ⟶ Y) :
    HEq (Functor.isoWhiskerLeft (LocalModel.assembly Y)
      ((setCoefficientFamily B).interchange a f))
      (Functor.isoWhiskerRight ((family B).interchange a f) (LocalModel.assembly X)) := by
  have h : (setCoefficientFamily B).interchange a f =
      eqToIso (rfl : Theory.modelPullback f ⋙ 𝟭 _ = 𝟭 _ ⋙ Theory.modelPullback f) :=
    constant_interchange B setTheorySemantics a f
  have k : (family B).interchange a f =
      eqToIso (rfl : pullback f ⋙ 𝟭 _ = 𝟭 _ ⋙ pullback f) :=
    constant_interchange B (semantics.{u}).toPseudoFunctor' a f
  rw [h, k]
  exact whisker_eq _ _ _ _ (assembly_square f).symm

end SHIGURE.Reconstruction.Translated
