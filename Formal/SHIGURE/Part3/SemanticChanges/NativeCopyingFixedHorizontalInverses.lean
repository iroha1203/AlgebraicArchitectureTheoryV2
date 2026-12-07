import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedHorizontalComposition

/-! # Comparing fixed horizontal changes by their original total isomorphisms -/

universe u v j h
noncomputable section

namespace SHIGURE.SemanticChanges.CopyingTheory.HasSharedIdentity

open AlgebraicGeometry CategoryTheory

variable {S T : Theory.{u}} {K : Signature.{u}} {X : Scheme.{u}}
  {names : Subsignature K S.signature} {A B C : Models S X}

/-- Equality-induced carrier maps can be cancelled on the left. -/
theorem cancel_left {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSharedIdentity names f) (hfg : HasSharedIdentity names (f ≫ g)) :
    HasSharedIdentity names g := by
  intro s
  obtain ⟨p, hp⟩ := hf s
  obtain ⟨q, hq⟩ := hfg s
  change f.hom.onSort (names.val.onSort s) ≫ g.hom.onSort (names.val.onSort s) = eqToHom q at hq
  rw [hp] at hq
  refine ⟨p.symm.trans q, ?_⟩
  calc
    _ = 𝟙 _ ≫ g.hom.onSort (names.val.onSort s) := (Category.id_comp _).symm
    _ = (eqToHom p.symm ≫ eqToHom p) ≫ g.hom.onSort (names.val.onSort s) := by
      rw [eqToHom_trans]
      rfl
    _ = eqToHom p.symm ≫ eqToHom q := by rw [Category.assoc, hq]
    _ = _ := eqToHom_trans _ _

/-- Equality-induced carrier maps can be cancelled on the right. -/
theorem cancel_right {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSharedIdentity names g) (hfg : HasSharedIdentity names (f ≫ g)) :
    HasSharedIdentity names f := by
  intro s
  obtain ⟨p, hp⟩ := hg s
  obtain ⟨q, hq⟩ := hfg s
  change f.hom.onSort (names.val.onSort s) ≫ g.hom.onSort (names.val.onSort s) = eqToHom q at hq
  rw [hp] at hq
  refine ⟨q.trans p.symm, ?_⟩
  calc
    _ = f.hom.onSort (names.val.onSort s) ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = f.hom.onSort (names.val.onSort s) ≫ (eqToHom p ≫ eqToHom p.symm) := by
      rw [eqToHom_trans]
      rfl
    _ = eqToHom q ≫ eqToHom p.symm := by rw [← Category.assoc, hq]
    _ = _ := eqToHom_trans _ _

/-- A pullback with aligned shared sorts reflects the identity test, since
its named carrier maps are the original target maps. -/
theorem of_interpretation {right : Subsignature K T.signature}
    {i : Interpretation S T} (same : i.onSort ∘ names.val.onSort = right.val.onSort)
    {D E : Models T X} {g : D ⟶ E} (hg : HasSharedIdentity names ((pullback i X).map g)) :
    HasSharedIdentity right g := by
  intro s
  have hs : i.onSort (names.val.onSort s) = right.val.onSort s := congrFun same s
  have h := hg s
  change ∃ p : D.obj.carrier (i.onSort (names.val.onSort s)) =
      E.obj.carrier (i.onSort (names.val.onSort s)),
    g.hom.onSort (i.onSort (names.val.onSort s)) = eqToHom p at h
  generalize i.onSort (names.val.onSort s) = t at hs h
  cases hs
  exact h

end SHIGURE.SemanticChanges.CopyingTheory.HasSharedIdentity

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J]

/-- Reflect the shared identity on the second state map from the actual
composite. The other factors are the first state map and the original κ. -/
private theorem strictTotalComp_cancelsFiber (F : Jᵒᵖ ⥤ Cat.{v,u})
    (P : (i : J) → {A B : F.obj (op i)} → (A ⟶ B) → Prop)
    (peq : ∀ (i : J) {A B : F.obj (op i)} (p : A = B), P i (eqToHom p))
    (pleft : ∀ (i : J) {A B C : F.obj (op i)} {f : A ⟶ B} {g : B ⟶ C},
      P i f → P i (f ≫ g) → P i g)
    (pright : ∀ (i : J) {A B C : F.obj (op i)} {f : A ⟶ B} {g : B ⟶ C},
      P i g → P i (f ≫ g) → P i f)
    {A B C : TotalCategory F.toPseudoFunctor'} {f : A ⟶ B} {g : B ⟶ C}
    (hf : P A.base f.fiber) (hfg : P A.base (f ≫ g).fiber) :
    P A.base ((F.map f.base.op).toFunctor.map g.fiber) := by
  rw [strictTotalComp_fiber] at hfg
  exact pright _ (peq _ _) (pleft _ hf hfg)

variable (D : ChosenInterpretations.{u} J) {K : Signature.{u}} {U : D.ClosedContextFamily}
  {R : Scheme.{u}ᵒᵖ} (names : SharedNames D U K)

/-- A theory isomorphism fixing the shared quotient triangle has the same
property in its original inverse direction. -/
theorem SharedTheoryArrow.inv {i l : J} (e : i ≅ l) (kept : SharedTheoryArrow D names e.hom) :
    SharedTheoryArrow D names e.inv := by
  let T := D.restrictedTheoryFunctor U.val U.property
  change (names i).val.ambientHom ≫ T.map e.hom = (names l).val.ambientHom at kept
  change (names l).val.ambientHom ≫ T.map e.inv = (names i).val.ambientHom
  rw [← kept, Category.assoc, ← T.map_comp, e.hom_inv_id, T.map_id]
  exact CategoryTheory.Category.comp_id ((names i).val.ambientHom)

/-- An original total isomorphism whose forward arrow fixes the shared
reduct has an inverse in the same actual fixed horizontal class. -/
theorem FixedHorizontal.inv
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'} (e : A ≅ B)
    (kept : FixedHorizontal D names e.hom) :
    FixedHorizontal D names e.inv := by
  let F := D.copyingModels U R
  let P (i : J) {M N : F.obj (op i)} (h : M ⟶ N) := HasSharedIdentity (names i) h
  let theory := (Pseudofunctor.CoGrothendieck.forget F.toPseudoFunctor').mapIso e
  have composite : FixesShared D names (e.hom ≫ e.inv) :=
    (congrArg (fun f : A ⟶ A => FixesShared D names f) e.hom_inv_id).mpr
      (FixedHorizontal.id D names A).2
  have state := strictTotalComp_cancelsFiber F P
    (fun _ {_ _} p => HasSharedIdentity.of_model_eq p)
    (fun _ {_ _ _ _ _} h k => HasSharedIdentity.cancel_left h k)
    (fun _ {_ _ _ _ _} h k => HasSharedIdentity.cancel_right h k)
    (f := e.hom) (g := e.inv) kept.2 composite
  exact ⟨SharedTheoryArrow.inv D names theory kept.1,
    HasSharedIdentity.of_interpretation (SharedTheoryArrow.sorts D names kept.1) state⟩

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
