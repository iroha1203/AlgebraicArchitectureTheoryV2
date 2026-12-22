import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRestrictions
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFamilyTransport
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.CoefficientLaws

/-! # Coherence of relative reconstruction with coefficients (Theorem 22.5)

The joint base can vary the category of inputs with the coefficient or
the allowed context. The natural comparison on a specified base change
transports its lift to the read lift. This determines both coherence
equations by cancellation over the corresponding input comparison.

## Implementation notes

Treat an input and its coefficient as one object of the joint base in Construction
20.5. Comparison of the chosen lifts then gives the square in Theorem 22.5. A
comparison of the two endpoint models alone would miss the action on their solution
arrows.
-/

noncomputable section

universe b h d e v u w z l n k i j m

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

namespace FamilyMap

variable {B : Type b} [Category.{h} B]
  (T : Pseudofunctor (LocallyDiscrete B) Cat.{e,d})
  {F : Pseudofunctor (LocallyDiscrete (Grothendieck T)) Cat.{v,u}}
  {G : Pseudofunctor (LocallyDiscrete (Grothendieck T)) Cat.{z,w}}
  (A : FamilyComparison F G)
  [∀ a : Grothendieck T, IsGroupoid (F.obj ⟨a⟩)]
  [∀ a : Grothendieck T, IsGroupoid (G.obj ⟨a⟩)]
  {a b c : B}

/-- Reading the solutions at one specified coefficient. -/
abbrev atCoefficient (a : B) : AtCoefficient T F a ⥤ AtCoefficient T G a :=
  restricted A (SolutionFamily.atInput T a)

/-- The comparison of coefficient changes, natural in every solution map. -/
def square (f : a ⟶ b) :
    atCoefficient T A a ⋙ rebase T G f ≅ rebase T F f ⋙ atCoefficient T A b :=
  changeIso A (T.map f.toLoc).toFunctor (inputChange T f)

/-- The coefficient square lies over the identity after both paths have reached the same new
input. -/
theorem square_base (f : a ⟶ b) (x : AtCoefficient T F a) :
    ((square T A f).hom.app x).base = 𝟙 _ := rfl

/-- The comparison takes the actual lift of a coefficient arrow to the
image of the original lift. -/
theorem square_lift (f : a ⟶ b) (x : AtCoefficient T F a) :
    through T G f ((atCoefficient T A a).obj x) ≫
        (joint T G b).map ((square T A f).hom.app x) = (total A).map (through T F f x) :=
  change_square A (T.map f.toLoc).toFunctor (inputChange T f) x

/-- Coherence with the original, potentially nonidentity input unit. -/
theorem coefficient_unit (x : AtCoefficient T F a) :
    (square T A (𝟙 a)).inv.app x ≫
      (rebaseUnit T G a).hom.app ((atCoefficient T A a).obj x) =
        (atCoefficient T A a).map ((rebaseUnit T F a).hom.app x) := by
  rw [← cancel_epi ((square T A (𝟙 a)).hom.app x),Iso.hom_inv_id_app_assoc]
  apply cancel_along G (SolutionFamily.atInput T a)
    (through T G (𝟙 a) ((atCoefficient T A a).obj x))
  · change _ = 𝟙 _ ≫ (T.mapId ⟨a⟩).hom.toNatTrans.app x.base
    rw [Category.id_comp]
    rfl
  · rw [through_unit,CategoryTheory.Functor.map_comp,← Category.assoc,square_lift]
    change 𝟙 _ = (total A).map (through T F (𝟙 a) x) ≫
      (total A).map ((joint T F a).map ((rebaseUnit T F a).hom.app x))
    rw [← CategoryTheory.Functor.map_comp,through_unit,CategoryTheory.Functor.map_id]

/-- The comparison for two successive coefficient arrows, in the
direction from changing read objects to reading changed objects. -/
theorem square_comp (f : a ⟶ b) (g : b ⟶ c) (x : AtCoefficient T F a) :
    (rebaseComp T G f g).hom.app ((atCoefficient T A a).obj x) ≫
      (rebase T G g).map ((square T A f).hom.app x) ≫
        (square T A g).hom.app ((rebase T F f).obj x) =
    (square T A (f ≫ g)).hom.app x ≫
      (atCoefficient T A c).map ((rebaseComp T F f g).hom.app x) := by
  apply cancel_along G (SolutionFamily.atInput T c)
    (through T G (f ≫ g) ((atCoefficient T A a).obj x))
  · change (T.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.base ≫
      (T.map g.toLoc).toFunctor.map (𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ (T.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.base
    rw [CategoryTheory.Functor.map_id,Category.id_comp]
    exact (congrArg (fun k => (T.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.base ≫ k)
      (Category.id_comp (𝟙 _))).trans (Category.comp_id _)
  · rw [CategoryTheory.Functor.map_comp,← Category.assoc,through_comp,
      CategoryTheory.Functor.map_comp,Category.assoc,← Category.assoc (through T G g _),
      through_naturality,Category.assoc,← Category.assoc,square_lift]
    change (total A).map (through T F f x) ≫
        through T G g ((atCoefficient T A b).obj ((rebase T F f).obj x)) ≫
        (joint T G c).map ((square T A g).hom.app ((rebase T F f).obj x)) = _
    rw [square_lift,CategoryTheory.Functor.map_comp,← Category.assoc,square_lift]
    change (total A).map (through T F f x) ≫
        (total A).map (through T F g ((rebase T F f).obj x)) =
      (total A).map (through T F (f ≫ g) x) ≫
        (total A).map ((joint T F c).map ((rebaseComp T F f g).hom.app x))
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,through_comp]

/-- The compositor equation in the orientation of Chapter 8. -/
theorem coefficient_comp (f : a ⟶ b) (g : b ⟶ c) (x : AtCoefficient T F a) :
    (square T A (f ≫ g)).inv.app x ≫
        (rebaseComp T G f g).hom.app ((atCoefficient T A a).obj x) =
      (atCoefficient T A c).map ((rebaseComp T F f g).hom.app x) ≫
        (square T A g).inv.app ((rebase T F f).obj x) ≫
          (rebase T G g).map ((square T A f).inv.app x) := by
  rw [← cancel_epi ((square T A (f ≫ g)).hom.app x),Iso.hom_inv_id_app_assoc,
    ← Category.assoc,← square_comp]
  simp only [Category.assoc,Iso.hom_inv_id_app_assoc,← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id_app]
  exact ((congrArg (fun k => (rebaseComp T G f g).hom.app ((atCoefficient T A a).obj x) ≫ k)
    ((rebase T G g).map_id ((atCoefficient T A a ⋙ rebase T G f).obj x))).trans
      (Category.comp_id _)).symm

/-- Strong comparison of the actual coefficient families, including their
unit and composition data. -/
def coefficients : FamilyComparison (coefficientFamily T F) (coefficientFamily T G) where
  app := atCoefficient T A
  naturality f := (square T A f).symm
  unit _ := coefficient_unit T A
  composition := coefficient_comp T A

end FamilyMap

namespace Presentation

variable {B : Type b} [Category.{h} B] (T : Pseudofunctor (LocallyDiscrete B) Cat.{e,d})
  {R : Records.{max b d,max h e,v,u,w,m} (Grothendieck T)}
  (P : Presentation.{max b d,max h e,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{max b d,max h e,v,u,w,m,k} R)

/-- The preceding laws applied to both independently constructed evaluations. -/
def coefficientReading :
    FamilyComparison (coefficientFamily T A.family)
      (coefficientFamily T (P.evaluation A).family) :=
  FamilyMap.coefficients T (P.comparison A)

/-- Relative reconstruction on every specified input category, over the
coefficient and context arrows of the joint base. -/
theorem coefficient_isEquivalence (a : B) :
    ((P.coefficientReading T A).app a).IsEquivalence := by
  letI : ∀ x : Grothendieck T, ((P.comparison A).app x).IsEquivalence :=
    fun x => (P.atInput A x).isEquivalence_functor
  exact FamilyMap.restricted_isEquivalence (P.comparison A) (SolutionFamily.atInput T a)

end Presentation

end SHIGURE.Reconstruction.Relative
