import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Coherence
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Interchange

/-! # The category of solutions at each coefficient

## Implementation notes

Construction 20.5 requires coefficient change of all the solutions over
an input groupoid. We apply the joint action to the canonical coefficient
arrows of the input family. Thus a changing input category and nontrivial
input comparators are allowed. Both the unit and the composite comparison
are determined by their projections and the factorization through the lifts.
-/

universe b h d e v u

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor

variable {B : Type b} [Category.{h} B]
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{e,d})
  (F : Pseudofunctor (LocallyDiscrete (Grothendieck G)) Cat.{v,u})

/-- All solutions over the inputs for the specified coefficient. In Construction
20.5, `G` is the input family and `F` the conditional family on its joint base. -/
abbrev AtCoefficient (a : B) := Grothendieck (along F (atInput G a))

/-- The embedding of a solution and its input into the joint category. -/
abbrev joint (a : B) := includeAlong F (atInput G a)

variable [∀ x : Grothendieck G, IsGroupoid (F.obj ⟨x⟩)]

/-- The entire solution category over one coefficient is a groupoid when
its input comparisons are isomorphisms. -/
theorem atCoefficient_isGroupoid (a : B) [IsGroupoid (G.obj ⟨a⟩)] :
    IsGroupoid (AtCoefficient G F a) := along_isGroupoid F (atInput G a)

variable {a b c : B}

/-- Change coefficients on every solution and comparison in Construction 20.5. -/
def rebase (f : a ⟶ b) : AtCoefficient G F a ⥤ AtCoefficient G F b :=
  coefficientChange F (G.map f.toLoc).toFunctor (inputChange G f)

/-- The projection is compatible with reindexing by the input functor. -/
theorem rebase_projection (f : a ⟶ b) :
    rebase G F f ⋙ Grothendieck.forget (along F (atInput G b)) =
      Grothendieck.forget (along F (atInput G a)) ⋙ (G.map f.toLoc).toFunctor := rfl

/-- The lift of the coefficient arrow in the joint category of solutions. -/
def through (f : a ⟶ b) (x : AtCoefficient G F a) :
    (joint G F a).obj x ⟶ (joint G F b).obj ((rebase G F f).obj x) :=
  changeLift F (G.map f.toLoc).toFunctor (inputChange G f) x

/-- Coefficient change commutes with transport of the full comparison,
including its input isomorphism. -/
theorem through_naturality (f : a ⟶ b) {x y : AtCoefficient G F a} (γ : x ⟶ y) :
    through G F f x ≫ (joint G F b).map ((rebase G F f).map γ) =
      (joint G F a).map γ ≫ through G F f y :=
  changeArrow_square F (G.map f.toLoc).toFunctor (inputChange G f) γ

/-- The unit of the input pseudofunctor induces the comparison for identity
coefficient change on solutions. -/
def rebaseUnit (a : B) : rebase G F (𝟙 a) ≅ 𝟭 (AtCoefficient G F a) :=
  changeUnit F (G.map (𝟙 a).toLoc).toFunctor (inputChange G (𝟙 a))
    (Cat.Hom.toNatIso (G.mapId ⟨a⟩)) (inputChange_unit G a)

/-- Comparison of transport along a composite coefficient map with the two
successive transports. No composite map is required to act strictly. -/
def rebaseComp (f : a ⟶ b) (g : b ⟶ c) :
    rebase G F (f ≫ g) ≅ rebase G F f ⋙ rebase G F g :=
  changeComp F (G.map f.toLoc).toFunctor (G.map g.toLoc).toFunctor
    (G.map (f ≫ g).toLoc).toFunctor (inputChange G f) (inputChange G g)
    (inputChange G (f ≫ g)) (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc))
    (inputChange_comp G f g)

/-- The solution unit projects to the input unit. -/
theorem rebaseUnit_base (x : AtCoefficient G F a) :
    ((rebaseUnit G F a).hom.app x).base = (G.mapId ⟨a⟩).hom.toNatTrans.app x.base := rfl

/-- The solution compositor projects to the input compositor. -/
theorem rebaseComp_base (f : a ⟶ b) (g : b ⟶ c) (x : AtCoefficient G F a) :
    ((rebaseComp G F f g).hom.app x).base =
      (G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.base := rfl

/-- The identity coefficient lift followed by its comparison is the identity
in the joint family. -/
theorem through_unit (x : AtCoefficient G F a) :
    through G F (𝟙 a) x ≫ (joint G F a).map ((rebaseUnit G F a).hom.app x) = 𝟙 _ :=
  changeUnit_fac F _ (inputChange G (𝟙 a)) _ (inputChange_unit G a) x

/-- The comparison of two consecutive coefficient changes is characterized
by the triangle of joint lifts. -/
theorem through_comp (f : a ⟶ b) (g : b ⟶ c) (x : AtCoefficient G F a) :
    through G F (f ≫ g) x ≫ (joint G F c).map ((rebaseComp G F f g).hom.app x) =
      through G F f x ≫ through G F g ((rebase G F f).obj x) :=
  changeComp_fac F _ _ _ (inputChange G f) (inputChange G g) (inputChange G (f ≫ g))
    _ (inputChange_comp G f g) x

end SHIGURE.SolutionFamily
