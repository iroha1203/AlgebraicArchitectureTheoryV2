import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryChanges

/-! # Identity and composition in the actual fixed Set row

The unit and composite are computed in the original model categories.
The only extra transport after the actual κ accounts for the original
index functor taking composition to composition.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory CategoryTheory.Bicategory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)

/-- The original quotient sort map at an allowed theory arrow. -/
abbrev indexSort {a b : J} (v : a ⟶ b) :
    (I.obj a).theory.signature.SortType → (I.obj b).theory.signature.SortType :=
  Theory.sortMap (ClosedFixedTheory.Hom.theoryHom (I.map v))

/-- Setting 7.1 sort rule. Functoriality of the theory row reduces the identity index translation to
the identity on each carrier label. -/
theorem indexSort_id (a : J) (s : (I.obj a).theory.signature.SortType) :
    indexSort I (𝟙 a) s = s := by
  unfold indexSort
  rw [I.map_id a, ClosedFixedTheory.Hom.theoryHom_id, Theory.sortMap_id]
  rfl

/-- The composite index arrow acts by the two original sort maps in order. -/
theorem indexSort_comp {a b c : J} (v : a ⟶ b) (w : b ⟶ c)
    (s : (I.obj a).theory.signature.SortType) :
    indexSort I (v ≫ w) s = indexSort I w (indexSort I v s) := by
  simp only [indexSort, Functor.map_comp, ClosedFixedTheory.Hom.theoryHom_comp,
    Theory.sortMap_comp, Function.comp_apply]

/-- The actual κ component followed by transport along the index functor's
composition equality. -/
def indexedKappa {a b c : J} (v : a ⟶ b) (w : b ⟶ c)
    (M : (I.obj c).fixedModels D) :
    ((ClosedFixedTheory.pullback D (I.map w) ⋙ ClosedFixedTheory.pullback D (I.map v)).obj M) ⟶
      (ClosedFixedTheory.pullback D (I.map (v ≫ w))).obj M :=
  (ClosedFixedTheory.kappa D (I.map v) (I.map w)).hom.app M ≫
    eqToHom (congrArg (fun f => (ClosedFixedTheory.pullback D f).obj M) (I.map_comp v w).symm)

/-- The total identity uses the actual unit η of its fixed Set model
followed by its index equality. -/
theorem state_id (A : TotalCategory (semantics I D)) :
    (𝟙 A : A ⟶ A).fiber = (ClosedFixedTheory.eta D (I.obj A.base)).hom.app A.fiber ≫
      eqToHom (congrArg (fun f => (ClosedFixedTheory.pullback D f).obj A.fiber)
        (I.map_id A.base).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
  simp only [Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app,
    ClosedFixedTheory.eta_hom_app, eqToHom_trans]

/-- The total composite uses the actual pulled-back fixed state and actual κ. -/
theorem state_comp {A B C : TotalCategory (semantics I D)} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).fiber =
      f.fiber ≫ (ClosedFixedTheory.pullback D (I.map f.base)).map g.fiber ≫
      indexedKappa I D f.base g.base C.fiber := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [indexedKappa, Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app,
    ClosedFixedTheory.kappa_hom_app, eqToHom_trans]
  rfl

end SHIGURE.SemanticChanges.NativeSetFixedTheory
