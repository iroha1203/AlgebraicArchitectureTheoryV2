import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedHorizontalObjects

/-! # The original units and κ preserve the fixed horizontal arrows -/

universe u v j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J]

/-- In a strict native row, the actual total unit is the original
model equality transport at the identity theory arrow. -/
theorem strictTotalId_fiber (F : Jᵒᵖ ⥤ Cat.{v,u}) (A : TotalCategory F.toPseudoFunctor') :
    (𝟙 A : A ⟶ A).fiber =
      eqToHom (congrArg (fun P : F.obj (op A.base) ⟶ F.obj (op A.base) =>
        P.toFunctor.obj A.fiber) (F.map_id (op A.base)).symm) := by
  let p := (F.map_id (op A.base)).symm
  change (eqToHom p).toNatTrans.app A.fiber = _
  rw [Cat.eqToHom_app _ _ p A.fiber]

/-- In a strict native row, the actual total compositor is equality transport
after the two original fiber maps. -/
theorem strictTotalComp_fiber (F : Jᵒᵖ ⥤ Cat.{v,u})
    {A B C : TotalCategory F.toPseudoFunctor'} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).fiber =
      f.fiber ≫ (F.map f.base.op).toFunctor.map g.fiber ≫
        eqToHom (congrArg (fun P : F.obj (op C.base) ⟶ F.obj (op A.base) =>
          P.toFunctor.obj C.fiber) (F.map_comp g.base.op f.base.op).symm) := by
  let p := (F.map_comp g.base.op f.base.op).symm
  change f.fiber ≫ (F.map f.base.op).toFunctor.map g.fiber ≫
    (eqToHom p).toNatTrans.app C.fiber = _
  rw [Cat.eqToHom_app _ _ p C.fiber]

/-- Keep the original coefficient/model predicates abstract while applying
the exact composition formula in the original three fibers. -/
theorem strictTotalComp_preservesFiber (F : Jᵒᵖ ⥤ Cat.{v,u})
    (P : (i : J) → {A B : F.obj (op i)} → (A ⟶ B) → Prop)
    (peq : ∀ (i : J) {A B : F.obj (op i)} (p : A = B), P i (eqToHom p))
    (pcomp : ∀ (i : J) {A B C : F.obj (op i)} {f : A ⟶ B} {g : B ⟶ C},
      P i f → P i g → P i (f ≫ g))
    {A B C : TotalCategory F.toPseudoFunctor'} {f : A ⟶ B} {g : B ⟶ C}
    (hf : P A.base f.fiber) (hg : P A.base ((F.map f.base.op).toFunctor.map g.fiber)) :
    P A.base (f ≫ g).fiber := by
  rw [strictTotalComp_fiber]
  exact pcomp _ hf (pcomp _ hg (peq _ _))

variable (D : ChosenInterpretations.{u} J) {K : Signature.{u}} {U : D.ClosedContextFamily}
  {R : Scheme.{u}ᵒᵖ} (names : SharedNames D U K)

/-- The original shared quotient triangle determines the shared sort map of
the selected representative, without any literal syntax requirement. -/
theorem SharedTheoryArrow.sorts {i l : J} {f : i ⟶ l}
    (kept : SharedTheoryArrow D names f) :
    (U.property.representative f).restrictedInterpretation.onSort ∘ (names i).val.onSort =
      (names l).val.onSort := by
  let T := D.restrictedTheoryFunctor U.val U.property
  have triangle : (names i).val.ambientHom ≫ T.map f = (names l).val.ambientHom := kept
  have sorts := congrArg Theory.sortMap triangle
  rw [Theory.sortMap_comp, SignatureNames.ambientHom_sortMap, SignatureNames.ambientHom_sortMap] at sorts
  exact sorts

/-- The original identity theory map preserves the shared triangle. -/
theorem SharedTheoryArrow.id (i : J) : SharedTheoryArrow D names (𝟙 i) := by
  let T := D.restrictedTheoryFunctor U.val U.property
  change (names i).val.ambientHom ≫ T.map (𝟙 i) = (names i).val.ambientHom
  rw [T.map_id]
  exact CategoryTheory.Category.comp_id ((names i).val.ambientHom)

/-- Composing two original allowed theory arrows keeps the quotient triangle. -/
theorem SharedTheoryArrow.comp {i l m : J} {f : i ⟶ l} {g : l ⟶ m}
    (hf : SharedTheoryArrow D names f) (hg : SharedTheoryArrow D names g) :
    SharedTheoryArrow D names (f ≫ g) := by
  let T := D.restrictedTheoryFunctor U.val U.property
  change (names i).val.ambientHom ≫ T.map (f ≫ g) = (names m).val.ambientHom
  change (names i).val.ambientHom ≫ T.map f = (names l).val.ambientHom at hf
  change (names l).val.ambientHom ≫ T.map g = (names m).val.ambientHom at hg
  rw [T.map_comp, ← Category.assoc, hf]
  exact hg

/-- The actual identity lies in the fixed horizontal class. -/
theorem FixedHorizontal.id (A : TotalCategory (D.copyingModels U R).toPseudoFunctor') :
    FixedHorizontal D names (𝟙 A) := by
  refine ⟨SharedTheoryArrow.id D names A.base, ?_⟩
  change HasSharedIdentity (names A.base) (𝟙 A : A ⟶ A).fiber
  rw [strictTotalId_fiber (D.copyingModels U R) A]
  exact HasSharedIdentity.of_model_eq _

/-- The fixed horizontal class is closed under the actual total composition.
The state proof uses the original pullback map and the original κ. -/
theorem FixedHorizontal.comp
    {A B C : TotalCategory (D.copyingModels U R).toPseudoFunctor'} {f : A ⟶ B} {g : B ⟶ C}
    (hf : FixedHorizontal D names f) (hg : FixedHorizontal D names g) :
    FixedHorizontal D names (f ≫ g) := by
  refine ⟨SharedTheoryArrow.comp D names hf.1 hg.1, ?_⟩
  let F := D.copyingModels U R
  let P (i : J) {M N : F.obj (op i)} (h : M ⟶ N) := HasSharedIdentity (names i) h
  exact strictTotalComp_preservesFiber F P
    (fun _ {_ _} p => HasSharedIdentity.of_model_eq p)
    (fun _ {_ _ _ _ _} h k => HasSharedIdentity.comp h k)
    (f := f) (g := g) hf.2
    (HasSharedIdentity.interpretation (SharedTheoryArrow.sorts D names hf.1) hg.2)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
