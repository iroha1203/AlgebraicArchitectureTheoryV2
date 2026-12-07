import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly

/-! # Fiber predicates stable under strict interchange -/

universe u v j h c d
noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J]

/-- The whole naturality comparison yields the equality-induced map in the
actual destination fiber, with the source and target Cat functors kept intact. -/
private theorem strictInterchange_app
    {F G : TheorySemantics.{j,h,u,v} J} (α : F ⟶ G)
    {i k : J} (f : i ⟶ k)
    (p : F.map f.op.toLoc ≫ α.app ⟨op i⟩ = α.app ⟨op k⟩ ≫ G.map f.op.toLoc)
    (hp : α.naturality f.op.toLoc = eqToIso p)
    (B : F.obj ⟨op k⟩) :
    (α.naturality f.op.toLoc).hom.toNatTrans.app B =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor p) B) := by
  have χ : Cat.Hom.toNatIso (α.naturality f.op.toLoc) =
      eqToIso (congrArg Cat.Hom.toFunctor p) :=
    (congrArg Cat.Hom.toNatIso hp).trans (TheoryRows.natIso_transport p)
  change (Cat.Hom.toNatIso (α.naturality f.op.toLoc)).hom.app B = _
  rw [χ, eqToIso.hom, eqToHom_app]

/-- A total map of a strict comparison preserves every destination-fiber
predicate stable under postcomposition by equality transports. -/
theorem strictTotalMap_preservesFiber
    {F G : TheorySemantics.{j,h,u,v} J} (α : F ⟶ G)
    (P : (i : J) → {M N : G.obj ⟨op i⟩} → (M ⟶ N) → Prop)
    (append : ∀ (i : J) {M N L : G.obj ⟨op i⟩} (g : M ⟶ N) (e : N = L),
      P i g → P i (g ≫ eqToHom e))
    {A B : TotalCategory F} (f : A ⟶ B)
    (p : F.map f.base.op.toLoc ≫ α.app ⟨op A.base⟩ =
      α.app ⟨op B.base⟩ ≫ G.map f.base.op.toLoc)
    (hp : α.naturality f.base.op.toLoc = eqToIso p)
    (hf : P A.base ((α.app ⟨op A.base⟩).toFunctor.map f.fiber)) :
    P A.base ((Pseudofunctor.CoGrothendieck.map α).map f).fiber := by
  rw [Pseudofunctor.CoGrothendieck.map_map_fiber, strictInterchange_app α f.base p hp B.fiber]
  exact append A.base _ (Functor.congr_obj (congrArg Cat.Hom.toFunctor p) B.fiber) hf

/-- Each existing strict row change uses its original square in the total
fiber-preservation theorem. -/
theorem TheoryRows.change_preservesFiber
    {C : Type c} [Category.{d} C]
    (rows : TheoryRows.{c,d,j,h,v,u} C Jᵒᵖ)
    {R S : C} (b : R ⟶ S)
    (P : (i : J) → {M N : (rows.row S).obj (op i)} → (M ⟶ N) → Prop)
    (append : ∀ (i : J) {M N L : (rows.row S).obj (op i)} (g : M ⟶ N) (e : N = L),
      P i g → P i (g ≫ eqToHom e))
    {A B : TotalCategory (rows.row R).toPseudoFunctor'}
    (f : A ⟶ B)
    (hf : P A.base (((rows.change b).app ⟨op A.base⟩).toFunctor.map f.fiber)) :
    P A.base ((Pseudofunctor.CoGrothendieck.map (rows.change b)).map f).fiber := by
  let p := rows.square b f.base.op.toLoc.as
  refine strictTotalMap_preservesFiber (rows.change b) P append f p ?_ hf
  change Cat.Hom.isoMk (eqToIso (congrArg Cat.Hom.toFunctor p)) = eqToIso p
  rw [← TheoryRows.natIso_transport p, Cat.Hom.isoMk_toNatIso]

end SHIGURE.SemanticChanges
