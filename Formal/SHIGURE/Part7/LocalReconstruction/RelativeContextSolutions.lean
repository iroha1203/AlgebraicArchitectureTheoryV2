import Formal.SHIGURE.Part7.LocalReconstruction.RelativeContextTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRestrictions

/-! # The context square on all solutions (Theorem 22.5)

## Implementation notes

The chosen context specifies inputs and input arrows that retain the
required supports and carriers of the chosen mode. No test changes
on these questions. Work over their actual images in the joint base.
The restricted category keeps the original input arrow since distinct
arrows can have the same image. The graph square below compares both
positive and negative answers.
-/

noncomputable section

universe b h v u w m k i j l n d e f g

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

namespace FamilyMap

variable {U : Type b} [Category.{h} U] {I : Type d} [Category.{e} I]
    {F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}}
    {G : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}}

/-- The fiber equivalences lift a comparison with its joint image and
its retained input arrow, without faithfulness of the context inclusion. -/
theorem restricted_lift (A : FamilyComparison F G) [∀ a : U, (A.app a).IsEquivalence]
    (q : I ⥤ U) {x y : Grothendieck (along F q)} (τ : x.base ⟶ y.base)
    (g : (restricted A q).obj x ⟶ (restricted A q).obj y) (hg : g.base = τ) :
    ∃! f : x ⟶ y, f.base = τ ∧ (total A).map ((includeAlong F q).map f) =
      (includeAlong G q).map g := by
  let L := restricted A q
  let E := restrictedFullyFaithful A q
  let k : x ⟶ y := E.preimage g
  have e : L.map k = g := E.map_preimage g
  refine ⟨k, ⟨(congrArg Pseudofunctor.Grothendieck.Hom.base e).trans hg,
    congrArg (includeAlong G q).map e⟩, ?_⟩
  intro m hm
  apply E.map_injective
  rw [e]
  exact along_hom_ext _ _ (hm.1.trans hg.symm) hm.2

end FamilyMap

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{b,h,v,u,w,m,k} R)
  {I : Type d} [Category.{e} I] (q : I ⥤ U)

/-- In retained input names, the realization still uses precisely the
original arrow entries. -/
theorem input_restriction {J : Type f} [Category.{g} J] (N : U ≌ J) (i : I ⥤ J) :
    FunctorTables.restrict i (P.inputs N) =
      FunctorTables.read (i ⋙ N.inverse ⋙ realization P.localRecords) :=
  FunctorTables.restrict_read _ _

/-- Restrict the equivalence of solutions to the retained inputs, before
changing their names. The projection still remembers the input arrow. -/
def context :
    Grothendieck (along A.family q) ≌ Grothendieck (along (P.evaluation A).family q) :=
  letI : ∀ a : U, ((P.comparison A).app a).IsEquivalence :=
    fun a => (P.atInput A a).isEquivalence_functor
  letI := FamilyMap.restricted_isEquivalence (P.comparison A) q
  (FamilyMap.restricted (P.comparison A) q).asEquivalence

/-- On the retained solution tables the context square is literal equality,
even though the movement of the endpoint need not be strict. -/
theorem context_tables :
    FunctorTables.restrict (includeAlong A.family q) (FunctorTables.read (P.total A)) =
      FunctorTables.read ((P.context A q).functor ⋙ includeAlong (P.evaluation A).family q) :=
  (FunctorTables.restrict_read _ _).trans
    (congrArg FunctorTables.read (FamilyMap.restriction (P.comparison A) q).symm)

/-- Every local arrow over a particular retained input arrow recovers
a unique comparison over that arrow with precisely the given joint image. -/
theorem context_lift {x y : Grothendieck (along A.family q)} (τ : x.base ⟶ y.base)
    (g : (P.context A q).functor.obj x ⟶ (P.context A q).functor.obj y) (hg : g.base = τ) :
    ∃! f : x ⟶ y, f.base = τ ∧ (P.total A).map ((includeAlong A.family q).map f) =
      (includeAlong (P.evaluation A).family q).map g := by
  letI : ∀ a : U, ((P.comparison A).app a).IsEquivalence :=
    fun a => (P.atInput A a).isEquivalence_functor
  exact FamilyMap.restricted_lift (P.comparison A) q τ g hg

end Presentation

end SHIGURE.Reconstruction.Relative
