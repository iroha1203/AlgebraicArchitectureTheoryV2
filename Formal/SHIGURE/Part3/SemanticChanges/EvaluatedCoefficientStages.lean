import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientAssociativity

/-! # Theorem 7.7. Apply the two pastings uniformly in the scalar arrows

## Implementation notes

A change of the base arrow changes the fixed data of its strict image.
Index the actual one-stage and two-stage paths by their coefficient maps
while keeping the source and the evaluating pseudofunctor fixed.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type u} [Category.{v} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{w,z})
  {X : Type*} [Category* X] {R S T V : B}
  (E : X ⥤ F.obj ⟨R⟩)
  (L : ∀ {S : B}, (R ⟶ S) → X ⥤ F.obj ⟨S⟩)
  (M : ∀ {S T : B}, (R ⟶ S) → (S ⟶ T) → X ⥤ F.obj ⟨T⟩)
  (one : ∀ {S : B} (f : R ⟶ S), L f ≅ E ⋙ (F.map f.toLoc).toFunctor)
  (two : ∀ {S T : B} (f : R ⟶ S) (g : S ⟶ T), M f g ≅ L f ⋙ (F.map g.toLoc).toFunctor)
  (pair : ∀ {S T : B} (f : R ⟶ S) (g : S ⟶ T), M f g ≅ L (f ≫ g))
  (b : R ⟶ S) (c : S ⟶ T) (d : T ⟶ V)
  {N : X ⥤ F.obj ⟨V⟩} (last : N ≅ M b c ⋙ (F.map d.toLoc).toFunctor)

/-- The two bracketings agree for the supplied comparisons as soon as
each pair reads back to the native compositor at its actual images. -/
theorem readStages_assoc
    (cells : ∀ {S T : B} (f : R ⟶ S) (g : S ⟶ T),
      pair f g = readTower F f.toLoc g.toLoc (E := E) (one f) (two f g) (one (f ≫ g))) :
    last ≪≫ Functor.isoWhiskerRight (pair b c) (F.map d.toLoc).toFunctor ≪≫
      (two (b ≫ c) d).symm ≪≫ pair (b ≫ c) d =
    readTower F c.toLoc d.toLoc (E := L b) (two b c) last (two b (c ≫ d)) ≪≫
      pair b (c ≫ d) ≪≫ one (b ≫ (c ≫ d)) ≪≫
      Functor.isoWhiskerLeft E
        (Cat.Hom.toNatIso (F.map₂Iso (α_ b.toLoc c.toLoc d.toLoc))).symm ≪≫
      (one ((b ≫ c) ≫ d)).symm :=
  readTower_assoc F b.toLoc c.toLoc d.toLoc (E := E)
    (one b) (two b c) last (one (b ≫ c)) (two b (c ≫ d)) (two (b ≫ c) d)
    (one ((b ≫ c) ≫ d)) (one (b ≫ (c ≫ d))) (cells b c) (cells (b ≫ c) d) (cells b (c ≫ d))

end SHIGURE.SemanticChanges.EvaluatedTransport
