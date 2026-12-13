import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContext

/-! # The ordered native Set contexts retaining one named vocabulary

The support of the original chosen interpretations is recorded in the
existing closed family. An inclusion also retains each original fixed name.
Identity and composition of such inclusions follow by comparing the five
typed name maps in the native declarations. The actual fixed-model rows
have strict identity and composition by faithful forgetting to Part I.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory Opposite SetTheory
open DeclarationContext NativeSetTotalConsumers

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J}

/-- Use equality on all five kinds of names to establish identity and composition of fixed-name
inclusions for Setup 7.1. -/
private theorem signatureNames_ext {A B : Signature.{u}} (f g : SignatureNames A B)
    (hs : f.onSort = g.onSort) (ht : f.onTotal = g.onTotal) (hr : f.onRel = g.onRel)
    (hp : f.onPartial = g.onPartial) (hq : f.onQuantity = g.onQuantity) : f = g := by
  cases f
  cases g
  cases hs
  cases ht
  cases hr
  cases hp
  cases hq
  rfl

/-- The identity declaration inclusion retains the identical fixed names. -/
theorem retainedContextNames_id {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    (n : Subsignature K (Selected.signature U)) :
    retainedContextNames (le_refl U) n = n := by
  apply Subtype.ext
  apply signatureNames_ext <;> funext k <;> apply Subtype.ext <;> rfl

/-- Retaining the same original name twice is retaining it along the composite inclusion. -/
theorem retainedContextNames_comp {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P}
    (f : U ≤ V) (g : V ≤ W) (n : Subsignature K (Selected.signature U)) :
    retainedContextNames (f.trans g) n =
      retainedContextNames g (retainedContextNames f n) := by
  apply Subtype.ext
  apply signatureNames_ext <;> funext k <;> rfl

/-- A supported selected context family with its original fixed vocabulary at every theory. -/
structure NamedContext (S : ChosenInterpretations.{u} J) (K : Signature.{u}) where
  ctx : S.ClosedContextFamily
  names : ∀ i, Subsignature K (Selected.signature (ctx.val i))
  fixed : PreservesNames S ctx names

namespace NamedContext

/-- Inclusions retain the same original names and the same allowed theory index category. -/
instance : LE (NamedContext S K) where
  le U V := ∃ h : U.ctx ≤ V.ctx, ∀ i, retainedContextNames (h i) (U.names i) = V.names i

/-- The context order of Setup 7.1 extends to inclusions preserving the shared names of Construction
7.5 because `retainedContextNames_id` and `retainedContextNames_comp` give reflexivity and
transitivity. -/
instance : Preorder (NamedContext S K) where
  le_refl U := ⟨le_refl _, fun i => retainedContextNames_id _ (U.names i)⟩
  le_trans U V W := by
    rintro ⟨f, sameUV⟩ ⟨g, sameVW⟩
    refine ⟨f.trans g, fun i => ?_⟩
    exact (retainedContextNames_comp (f i) (g i) (U.names i)).trans
      ((congrArg (retainedContextNames (g i)) (sameUV i)).trans (sameVW i))

/-- The actual permitted fixed-theory interpretations at all original indices. -/
abbrev theoryIndex (U : NamedContext S K) : J ⥤ ClosedFixedTheory K :=
  selectedFixedTheoryFunctor S U.ctx U.names U.fixed

/-- Transport the fixed-model restriction along the given equality of retained names to obtain the
required target row in Setup 7.1. -/
private def namedRestriction {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
    (h : U ≤ V) (n : Subsignature K (Selected.signature U))
    (m : Subsignature K (Selected.signature V)) (same : retainedContextNames h n = m)
    (D : Structure K) :
    FixedModel (Selected.theory V) m D ⥤ FixedModel (Selected.theory U) n D := by
  subst m
  exact retainedContextFixedRestriction h n D

/-- Use agreement of the retained names to compute the underlying model functor of named restriction
for Setup 7.1. -/
private theorem namedRestriction_forget {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
    (h : U ≤ V) (n : Subsignature K (Selected.signature U))
    (m : Subsignature K (Selected.signature V)) (same : retainedContextNames h n = m)
    (D : Structure K) :
    namedRestriction h n m same D ⋙ FixedModel.forget =
      FixedModel.forget ⋙ Selected.modelRestriction h := by
  subst m
  exact retainedContextFixedRestriction_forget h n D

/-- For a common signature inclusion and datum, recover equality of fixed models from their
underlying models to compare restriction rows in Setup 7.1. -/
private theorem fixedModel_ext {T : Theory.{u}} {n : Subsignature K T.signature} {D : Structure K}
    {A B : FixedModel T n D} (same : A.model = B.model) : A = B := by
  cases A
  cases B
  cases same
  rfl

/-- Use faithful forgetting and equality of underlying functors to check the strict restriction laws
for fixed rows in Setup 7.1. -/
private theorem fixedFunctor_ext {C : Type*} [Category* C] {T : Theory.{u}}
    {n : Subsignature K T.signature} {D : Structure K}
    {F G : C ⥤ FixedModel T n D} (same : F ⋙ FixedModel.forget = G ⋙ FixedModel.forget) : F = G := by
  refine CategoryTheory.Functor.ext (fun A => fixedModel_ext (Functor.congr_obj same A)) ?_
  intro A B f
  apply (FixedModel.forget (T := T) (names := n) (data := D)).map_injective
  simpa only [Functor.map_comp, eqToHom_map] using Functor.congr_hom same f

variable (D : Structure K)

/-- Actual fixed-model restriction at one original theory index. -/
def restrictAt {U V : NamedContext S K} (h : U ≤ V) (i : J) :
    (V.theoryIndex.obj i).fixedModels D ⥤ (U.theoryIndex.obj i).fixedModels D :=
  namedRestriction (h.choose i) (U.names i) (V.names i) (h.choose_spec i) D

/-- This entire fixed-model functor forgets to the original native Part I declaration restriction. -/
theorem restrictAt_forget {U V : NamedContext S K} (h : U ≤ V) (i : J) :
    restrictAt D h i ⋙ FixedModel.forget =
      FixedModel.forget ⋙ Selected.modelRestriction (h.choose i) :=
  namedRestriction_forget (h.choose i) (U.names i) (V.names i) (h.choose_spec i) D

/-- The identity law holds on the original fixed objects and all fixed model arrows. -/
theorem restrictAt_id (U : NamedContext S K) (i : J) :
    restrictAt D (le_refl U) i = 𝟭 _ := by
  apply fixedFunctor_ext
  rw [restrictAt_forget]
  change FixedModel.forget ⋙ Selected.modelRestriction (le_refl (U.ctx.val i)) =
    𝟭 _ ⋙ FixedModel.forget
  rw [Selected.modelRestriction_id, Functor.comp_id, Functor.id_comp]

/-- Two successive restrictions agree as whole functors on the same retained fixed vocabulary. -/
theorem restrictAt_comp {U V W : NamedContext S K} (f : U ≤ V) (g : V ≤ W) (i : J) :
    restrictAt D g i ⋙ restrictAt D f i = restrictAt D (f.trans g) i := by
  apply fixedFunctor_ext
  calc
    _ = restrictAt D g i ⋙ (restrictAt D f i ⋙ FixedModel.forget) := Functor.assoc _ _ _
    _ = restrictAt D g i ⋙ (FixedModel.forget ⋙ Selected.modelRestriction (f.choose i)) := by
      rw [restrictAt_forget]
    _ = (restrictAt D g i ⋙ FixedModel.forget) ⋙ Selected.modelRestriction (f.choose i) :=
      (Functor.assoc _ _ _).symm
    _ = (FixedModel.forget ⋙ Selected.modelRestriction (g.choose i)) ⋙
        Selected.modelRestriction (f.choose i) := by rw [restrictAt_forget]
    _ = FixedModel.forget ⋙ Selected.modelRestriction ((f.trans g).choose i) := by
      rw [Functor.assoc, Selected.modelRestriction_comp]
    _ = _ := (restrictAt_forget D (f.trans g) i).symm

/-- Given both fixed triangles and agreement of retained names, construct the row transformation for
a supported inclusion in Setup 7.1. -/
private def ofNamesRowChange (U V : S.ClosedContextFamily) (h : U ≤ V)
    (n : ∀ i, Subsignature K (Selected.signature (U.val i)))
    (m : ∀ i, Subsignature K (Selected.signature (V.val i)))
    (smallFixed : PreservesNames S U n) (largeFixed : PreservesNames S V m)
    (same : (fun i => retainedContextNames (h i) (n i)) = m) :
    row (selectedFixedTheoryFunctor S V m largeFixed) D ⟶
      row (selectedFixedTheoryFunctor S U n smallFixed) D := by
  subst m
  exact (Retained.mk n smallFixed largeFixed : Retained S U V h).contextRowChange D

/-- Read the row transformation at one theory index as named restriction using the component of the
given name equality in Setup 7.1. -/
private theorem ofNamesRowChange_app (U V : S.ClosedContextFamily) (h : U ≤ V)
    (n : ∀ i, Subsignature K (Selected.signature (U.val i)))
    (m : ∀ i, Subsignature K (Selected.signature (V.val i)))
    (smallFixed : PreservesNames S U n) (largeFixed : PreservesNames S V m)
    (same : (fun i => retainedContextNames (h i) (n i)) = m) (i : Jᵒᵖ) :
    (ofNamesRowChange D U V h n m smallFixed largeFixed same).app i =
      (namedRestriction (h i.unop) (n i.unop) (m i.unop) (congrFun same i.unop) D).toCatHom := by
  subst m
  rfl

/-- The actual supported restriction square lifts to the fixed row, on every allowed theory arrow. -/
def restrictRow {U V : NamedContext S K} (h : U ≤ V) : row V.theoryIndex D ⟶ row U.theoryIndex D :=
  ofNamesRowChange D U.ctx V.ctx h.choose U.names V.names U.fixed V.fixed (funext h.choose_spec)

/-- The actual component is the original retained fixed-model functor. -/
theorem restrictRow_app {U V : NamedContext S K} (h : U ≤ V) (i : Jᵒᵖ) :
    (restrictRow D h).app i = (restrictAt D h i.unop).toCatHom :=
  ofNamesRowChange_app D U.ctx V.ctx h.choose U.names V.names U.fixed V.fixed (funext h.choose_spec) i

/-- Identity on fixed rows, derived at each original theory rather than assumed as a 2-cell. -/
theorem restrictRow_id (U : NamedContext S K) : restrictRow D (le_refl U) = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  rw [restrictRow_app]
  exact congrArg (fun f => f.toCatHom) (restrictAt_id D U i.unop)

/-- Composition on fixed rows, retaining the same original fixed vocabulary in both steps. -/
theorem restrictRow_comp {U V W : NamedContext S K} (f : U ≤ V) (g : V ≤ W) :
    restrictRow D g ≫ restrictRow D f = restrictRow D (f.trans g) := by
  apply NatTrans.ext
  funext i
  simp only [NatTrans.comp_app, restrictRow_app]
  apply Cat.ext
  exact restrictAt_comp D f g i.unop

/-- The supported contexts form a strict diagram of the actual fixed-model rows. -/
def modelRows : (NamedContext S K)ᵒᵖ ⥤ (Jᵒᵖ ⥤ Cat.{u,u+1}) where
  obj U := row U.unop.theoryIndex D
  map f := restrictRow D (leOfHom f.unop)
  map_id U := restrictRow_id D U.unop
  map_comp f g := (restrictRow_comp D (leOfHom g.unop) (leOfHom f.unop)).symm

end NamedContext

namespace Retained

variable {U V : S.ClosedContextFamily} {inside : U ≤ V} (R : Retained (K := K) S U V inside)

/-- The smaller selected fixed context in the existing pairwise restriction. -/
def smallContext : NamedContext S K := ⟨U, R.names, R.smallFixed⟩

/-- The larger selected fixed context retains exactly the original names. -/
def largeContext : NamedContext S K :=
  ⟨V, fun i => retainedContextNames (inside i) (R.names i), R.largeFixed⟩

/-- The retained context inclusion respects the chosen fixed names. -/
theorem namedInclusion : R.smallContext ≤ R.largeContext := ⟨inside, fun _ => rfl⟩

/-- The coherent diagram recovers precisely the already constructed pairwise row restriction. -/
theorem restrictRow_eq (D : Structure K) :
    NamedContext.restrictRow D R.namedInclusion = R.contextRowChange D := by
  apply NatTrans.ext
  funext i
  rw [NamedContext.restrictRow_app]
  rfl

end Retained
end SHIGURE.SemanticChanges.NativeSetFixedTheory
