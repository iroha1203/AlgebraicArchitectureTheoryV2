import Formal.SHIGURE.Part7.LocalReconstruction.ReadingComparisons
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-! # Transport of all five comparisons of Setting 7.1 (§22.2)

## Implementation notes

We work over the given coefficient category and theory category. An
isomorphism of categories at each entry transports the actual functors
on the two axes. The compatibility condition compares natural
isomorphisms with their endpoints identified. Its uniqueness rules out
inserting a nontrivial automorphism of the target while keeping the same
transported functors. The set realization below will identify this
construction with translation evaluated on primitive tables.
-/

noncomputable section
universe b h j i v u

namespace SHIGURE.Reconstruction

open CategoryTheory SemanticChanges

/-- Between two identified local functors, one comparison commutes with both
reading and assembly. The equality of the source and target functors is
built into the types of the original and transported cells. -/
theorem ReadingTransport.unique_compare
    {C D L M : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} L] [Category.{v} M]
    (e : Cat.of C ≅ Cat.of L) (d : Cat.of D ≅ Cat.of M)
    {F G : C ⥤ D} {U V : L ⥤ M} (α : F ≅ G)
    (hU : U = ReadingTransport.transport e d F)
    (hV : V = ReadingTransport.transport e d G) :
    ∃! δ : U ≅ V,
      HEq (Functor.isoWhiskerLeft e.hom.toFunctor δ)
        (Functor.isoWhiskerRight α d.hom.toFunctor) ∧
      HEq (Functor.isoWhiskerRight δ d.inv.toFunctor)
        (Functor.isoWhiskerLeft e.inv.toFunctor α) :=
  ⟨ReadingTransport.compare e d α hU hV,
    ⟨ReadingTransport.reading_compare e d α hU hV, ReadingTransport.assembly_compare e d α hU hV⟩,
    fun δ hδ => ReadingTransport.compare_unique e d α hU hV δ hδ.2⟩

namespace Family

variable {B : Type b} [Category.{h} B] {J : Type j} [Category.{i} J]
    (F : CoefficientTheoryFamily.{b,j,h,i,v,u} B J)
    {L : B → J → Cat.{v,u}} (e : ∀ R X, Cat.of (F.fiber R X) ≅ Cat.of (L R X))
    {X Y Z : J} {R S T : B}

/-- Pullback along a theory interpretation with the coefficient held fixed. -/
def pull (R : B) (f : X ⟶ Y) : L R Y ⥤ L R X :=
  ReadingTransport.transport (e R Y) (e R X) (F.theoryPullback R f)

/-- The effect of a coefficient map on every local object and arrow. -/
def change (a : R ⟶ S) (X : J) : L R X ⥤ L S X :=
  ReadingTransport.transport (e R X) (e S X) (F.coefficientChange a X)

/-- There is a unique compatible unit at the identity interpretation. -/
theorem theoryUnit (R : B) (X : J) :
    ∃! δ : 𝟭 (L R X) ≅ pull F e R (𝟙 X),
      HEq (Functor.isoWhiskerLeft (e R X).hom.toFunctor δ)
        (Functor.isoWhiskerRight (F.theoryUnit R X) (e R X).hom.toFunctor) ∧
      HEq (Functor.isoWhiskerRight δ (e R X).inv.toFunctor)
        (Functor.isoWhiskerLeft (e R X).inv.toFunctor (F.theoryUnit R X)) :=
  ReadingTransport.unique_compare (e R X) (e R X) (F.theoryUnit R X)
    (ReadingTransport.transport_id (e R X)).symm rfl

/-- The composite interpretation has the given comparison on every assembled model. -/
theorem theoryComposition (R : B) (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃! δ : pull F e R g ⋙ pull F e R f ≅ pull F e R (f ≫ g),
      HEq (Functor.isoWhiskerLeft (e R Z).hom.toFunctor δ)
        (Functor.isoWhiskerRight (F.theoryComposition R f g) (e R X).hom.toFunctor) ∧
      HEq (Functor.isoWhiskerRight δ (e R X).inv.toFunctor)
        (Functor.isoWhiskerLeft (e R Z).inv.toFunctor (F.theoryComposition R f g)) :=
  ReadingTransport.unique_compare (e R Z) (e R X) (F.theoryComposition R f g)
    (ReadingTransport.transport_comp (e R Z) (e R Y) (e R X)
      (F.theoryPullback R g) (F.theoryPullback R f)) rfl

/-- Transport the coefficient unit, including an actual scalar unitor when present. -/
theorem coefficientUnit (R : B) (X : J) :
    ∃! δ : change F e (𝟙 R) X ≅ 𝟭 (L R X),
      HEq (Functor.isoWhiskerLeft (e R X).hom.toFunctor δ)
        (Functor.isoWhiskerRight (F.coefficientUnit R X) (e R X).hom.toFunctor) ∧
      HEq (Functor.isoWhiskerRight δ (e R X).inv.toFunctor)
        (Functor.isoWhiskerLeft (e R X).inv.toFunctor (F.coefficientUnit R X)) :=
  ReadingTransport.unique_compare (e R X) (e R X) (F.coefficientUnit R X)
    rfl (ReadingTransport.transport_id (e R X)).symm

/-- The two-stage comparison acts by reading the original coefficient compositor. -/
theorem coefficientComposition (a : R ⟶ S) (c : S ⟶ T) (X : J) :
    ∃! δ : change F e a X ⋙ change F e c X ≅ change F e (a ≫ c) X,
      HEq (Functor.isoWhiskerLeft (e R X).hom.toFunctor δ)
        (Functor.isoWhiskerRight (F.coefficientComposition a c X) (e T X).hom.toFunctor) ∧
      HEq (Functor.isoWhiskerRight δ (e T X).inv.toFunctor)
        (Functor.isoWhiskerLeft (e R X).inv.toFunctor (F.coefficientComposition a c X)) :=
  ReadingTransport.unique_compare (e R X) (e T X) (F.coefficientComposition a c X)
    (ReadingTransport.transport_comp (e R X) (e S X) (e T X)
      (F.coefficientChange a X) (F.coefficientChange c X)) rfl

/-- The mixed comparison compares the same two orders on all local maps, even
when the original interchange is not equality transport. -/
theorem interchange (a : R ⟶ S) (f : X ⟶ Y) :
    ∃! δ : pull F e R f ⋙ change F e a X ≅ change F e a Y ⋙ pull F e S f,
      HEq (Functor.isoWhiskerLeft (e R Y).hom.toFunctor δ)
        (Functor.isoWhiskerRight (F.interchange a f) (e S X).hom.toFunctor) ∧
      HEq (Functor.isoWhiskerRight δ (e S X).inv.toFunctor)
        (Functor.isoWhiskerLeft (e R Y).inv.toFunctor (F.interchange a f)) :=
  ReadingTransport.unique_compare (e R Y) (e S X) (F.interchange a f)
    (ReadingTransport.transport_comp (e R Y) (e R X) (e S X)
      (F.theoryPullback R f) (F.coefficientChange a X))
    (ReadingTransport.transport_comp (e R Y) (e S Y) (e S X)
      (F.coefficientChange a Y) (F.theoryPullback S f))

end Family

end SHIGURE.Reconstruction
