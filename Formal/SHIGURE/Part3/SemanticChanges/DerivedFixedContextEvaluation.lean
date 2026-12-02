import Formal.SHIGURE.Part3.SemanticChanges.DerivedFixedDeclarationContexts
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedTransport

/-! # Primitive evaluation for derivably fixed representatives

The actual selected theory action computes the fixed components. Variable
components satisfy the original representative's translated primitive equations.
The context action restricts both endpoints and every comparison arrow.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j v

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData
variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)
variable (W : D.DerivedFixedRepresentatives) (U : D.SupportedFixedCtx W) (M : Structure D.fixedSignature)
variable {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)

/-- The fixed identity has the prescribed source and reindexed target carrier. -/
theorem derivedCarrierComparison (s : (DeclarationContext.Selected.signature (U.val.val i)).SortType)
    (fixed : s ∈ Set.range (D.selectedFixedNames U.val i).onSort) :
    A.model.obj.carrier s = B.model.obj.carrier ((D.selectedRepresentative U.val f).onSort s) := by
  obtain ⟨r,rfl⟩ := fixed
  exact (A.carrier_eq r).trans (((D.derivedFixedPullback W U M f).obj B).carrier_eq r).symm

/-- Replace only the shared components by prescribed identities. -/
noncomputable def derivedStateValues (H : D.SelectedSymbolValues U.val M f A B) :
    SetComparisonValues (D.selectedRepresentative U.val f) A.model B.model := by
  classical
  exact fun s x => if hs : s ∈ Set.range (D.selectedFixedNames U.val i).onSort then
    cast (D.derivedCarrierComparison W U M f A B s hs) x else H ⟨s,hs⟩ x

/-- The concrete strict fiber uses actual translated operations, relations
and partial domains evaluated in the restricted target model. -/
abbrev DerivedSymbols := {H : D.SelectedSymbolValues U.val M f A B //
  SetComparisonEquations (D.selectedRepresentative U.val f) A.model B.model
    (D.derivedStateValues W U M f A B H)}

/-- Reading a fixed-model arrow recovers its carrier maps on retained fixed sorts and variable sorts. -/
private theorem derived_state_values_read
    (h : A ⟶ (D.derivedFixedPullback W U M f).obj B) :
    D.derivedStateValues W U M f A B (fun s => (FixedModel.Hom.modelHom h).hom.onSort s.val) =
      (FixedModel.Hom.modelHom h).hom.onSort := by
  funext s x
  classical
  by_cases hs : s ∈ Set.range (D.selectedFixedNames U.val i).onSort
  · obtain ⟨r, rfl⟩ := hs
    rw [derivedStateValues, dif_pos ⟨r, rfl⟩]
    exact (FixedModel.Hom.fixes h r x).symm
  · simp only [derivedStateValues, dif_neg hs]

/-- Fixed set models provide a generated mode of the same total construction.
The target arrow is the actual fixed-model morphism of the restricted theory. -/
noncomputable def derivedFixedPrimitiveMode : PrimitiveTheoryMode (D.derivedFixedSemantics W U M) where
  Symbols f A B := D.DerivedSymbols W U M f A B
  evaluate f A B H := FixedModel.Hom.mk
    (setMixedReadout (D.selectedRepresentative U.val f) A.model B.model
      ⟨D.derivedStateValues W U M f A B H.val, H.property⟩) (by
        intro r x
        simp only [setMixedReadout_onSort, derivedStateValues]
        rw [dif_pos ⟨r, rfl⟩])
  recover f A B h := ⟨fun s => (FixedModel.Hom.modelHom h).hom.onSort s.val, by
    rw [derived_state_values_read]
    exact (setMixedOfHom (D.selectedRepresentative U.val f) A.model B.model (FixedModel.Hom.modelHom h)).property⟩
  evaluate_recover f A B h := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    exact congrFun (congrFun (D.derived_state_values_read W U M f A B h) s) x
  recover_evaluate f A B H := by
    apply Subtype.ext
    funext s x
    change D.derivedStateValues W U M f A B H.val s.val x = H.val s x
    simp only [derivedStateValues, dif_neg s.property]

/-- Fixed-set composition reads every component, including a variable
source sort whose image in the middle theory is fixed. -/
theorem derivedFixedPrimitive_comp {i k l : J} (f : i ⟶ k) (g : k ⟶ l)
    (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)
    (C : D.SelectedFixedModels U.val l M) (H : D.DerivedSymbols W U M f A B)
    (K : D.DerivedSymbols W U M g B C)
    (s : (DeclarationContext.Selected.signature (U.val.val i)).SortType) (x : A.model.obj.carrier s) :
    let mode := D.derivedFixedPrimitiveMode W U M
    let L := mode.comp (A := (⟨i,A⟩ : TotalCategory (D.derivedFixedSemantics W U M)))
      (B := ⟨k,B⟩) (C := ⟨l,C⟩) f g H K
    cast (congrArg C.model.obj.carrier (D.selectedRepresentative_comp_sort U.val f g s))
      (D.derivedStateValues W U M (f ≫ g) A C L.val s x) =
      D.derivedStateValues W U M g B C K.val ((D.selectedRepresentative U.val f).onSort s)
        (D.derivedStateValues W U M f A B H.val s x) := by
  let P := D.derivedFixedPrimitiveMode W U M
  let L := P.comp (A := (⟨i,A⟩ : TotalCategory (D.derivedFixedSemantics W U M)))
    (B := ⟨k,B⟩) (C := ⟨l,C⟩) f g H K
  let h := P.evaluate f A B H
  let k' := P.evaluate g B C K
  have read := P.evaluate_recover (f ≫ g) A C
    (h ≫ (D.derivedFixedPullback W U M f).map k' ≫
      ((D.derivedFixedSemantics W U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C)
  have values := congrArg (fun a : A ⟶ (D.derivedFixedPullback W U M (f ≫ g)).obj C =>
    (FixedModel.Hom.modelHom a).hom.onSort s x) read
  change D.derivedStateValues W U M (f ≫ g) A C L.val s x = _ at values
  change cast _ (D.derivedStateValues W U M (f ≫ g) A C L.val s x) = _
  rw [values]
  change cast _ ((FixedModel.forget.map (h ≫ (D.derivedFixedPullback W U M f).map k' ≫
    ((D.derivedFixedSemantics W U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C)).hom.onSort s x) = _
  simp only [D.derivedFixedSemantics_mapComp_inv_app, Functor.map_comp, eqToHom_map, Model.comp_apply,
    Model.eqToHom_apply, cast_cast, cast_eq]
  rfl

/-- The actual context restriction square is induced by equality of the two pullback functors. -/
private theorem derived_square {U V : D.SupportedFixedCtx W} (h : U ≤ V) {x y : LocallyDiscrete Jᵒᵖ} (f : x ⟶ y) :
    ((D.derivedFixedContextRestriction W h M).naturality f).hom =
      eqToHom (congrArg Functor.toCatHom (D.derivedRestriction_pullback_eq W h M f.as.unop)) :=
  congrArg Iso.hom (fixed_iso_of_eq _)

/-- The unit modification of restriction comes from the identity on selected models. -/
private def derivedUnitMod (U : (D.SupportedFixedCtx W)ᵒᵖ) :
    D.derivedFixedContextRestriction W (le_refl U.unop) M ≅ 𝟙 (D.derivedFixedSemantics W U.unop M) :=
  Pseudofunctor.StrongTrans.isoMk (fun i => Cat.Hom.isoMk
    (eqToIso (D.fixedRestriction_id M U.unop.val i.as.unop))) (by
      intro x y f
      simp only [fixed_iso_of_eq, D.derived_square, Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
        Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- The compositor of two restrictions comes from their exact composition on selected models. -/
private def derivedCompMod {X Y Z : (D.SupportedFixedCtx W)ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.derivedFixedContextRestriction W (leOfHom (f ≫ g).unop) M ≅
      D.derivedFixedContextRestriction W (leOfHom f.unop) M ≫
      D.derivedFixedContextRestriction W (leOfHom g.unop) M :=
  Pseudofunctor.StrongTrans.isoMk (fun i => Cat.Hom.isoMk
    (eqToIso (D.fixedRestriction_comp (U := Z.unop.val) (V := Y.unop.val) (W := X.unop.val)
      M (leOfHom g.unop) (leOfHom f.unop) i.as.unop))) (by
        intro x y u
        simp only [fixed_iso_of_eq, Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
          D.derived_square, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
          whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- The unit modification of the supported-context family, expressed on the independently selected model categories. -/
def derived_context_unit (X : D.SupportedFixedCtx W) :
    D.derivedFixedContextRestriction W (le_refl X) M ≅ 𝟙 (D.derivedFixedSemantics W X M) :=
  D.derivedUnitMod W M (Opposite.op X)

/-- The composition modification of restrictions on the three specified supported model categories. -/
def derived_context_composition {X Y Z : D.SupportedFixedCtx W} (h : X ≤ Y) (k : Y ≤ Z) :
    D.derivedFixedContextRestriction W (h.trans k) M ≅
      D.derivedFixedContextRestriction W k M ≫ D.derivedFixedContextRestriction W h M :=
  D.derivedCompMod W M (show Opposite.op Z ⟶ Opposite.op Y from (homOfLE k).op)
    (show Opposite.op Y ⟶ Opposite.op X from (homOfLE h).op)

/-- Pointwise equality transports on theory fibers compose coherently as modifications. -/
private def familyOfTransports {K : Type*} [Category* K] (F : K → TheorySemantics J)
    (map : ∀ {a b : K}, (a ⟶ b) → (F a ⟶ F b))
    (unit : ∀ a, map (𝟙 a) ≅ 𝟙 (F a))
    (comp : ∀ {a b c : K} (f : a ⟶ b) (g : b ⟶ c), map (f ≫ g) ≅ map f ≫ map g)
    (unitEq : ∀ a (i : LocallyDiscrete Jᵒᵖ), (map (𝟙 a)).app i = 𝟙 ((F a).obj i))
    (compEq : ∀ {a b c : K} (f : a ⟶ b) (g : b ⟶ c) i, (map (f ≫ g)).app i = (map f ≫ map g).app i)
    (unitHom : ∀ a i, (unit a).hom.as.app i = eqToHom (unitEq a i))
    (compHom : ∀ {a b c : K} (f : a ⟶ b) (g : b ⟶ c) i,
      (comp f g).hom.as.app i = eqToHom (compEq f g i))
    (compInv : ∀ {a b c : K} (f : a ⟶ b) (g : b ⟶ c) i,
      (comp f g).inv.as.app i = eqToHom (compEq f g i).symm) : CoefficientTheoryFamily K J := by
  refine LocallyDiscrete.mkPseudofunctor F (@map) unit (@comp) ?_ ?_ ?_
  all_goals
    intros
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro i
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.leftUnitor_hom_as_app, Pseudofunctor.StrongTrans.rightUnitor_hom_as_app,
      unitHom, compHom, compInv, CoefficientTheoryFamily.mod_transport, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- A functor equality supplies both arrows of the associated transport in the category of categories. -/
private theorem transport_components {C E : Type j} [Category.{v} C] [Category.{v} E]
    {F G : C ⥤ E} (e : F = G) :
    (Cat.Hom.isoMk (eqToIso e)).hom = eqToHom (congrArg Functor.toCatHom e) ∧
    (Cat.Hom.isoMk (eqToIso e)).inv = eqToHom (congrArg Functor.toCatHom e).symm := by
  cases e
  exact ⟨rfl, rfl⟩

/-- Actual contravariant declaration action, using the restricted named
interpretations and fixed-model restriction on objects and every map. -/
noncomputable def derivedFixedContextFamily : CoefficientTheoryFamily (D.SupportedFixedCtx W)ᵒᵖ J := by
  refine familyOfTransports (J := J) (K := (D.SupportedFixedCtx W)ᵒᵖ)
    (fun U => D.derivedFixedSemantics W U.unop M)
    (fun f => D.derivedFixedContextRestriction W (leOfHom f.unop) M)
    (D.derivedUnitMod W M) (D.derivedCompMod W M)
    (fun U i => congrArg Functor.toCatHom (D.fixedRestriction_id M U.unop.val i.as.unop))
    (fun {X Y Z} f g i => congrArg Functor.toCatHom (D.fixedRestriction_comp
      (U := Z.unop.val) (V := Y.unop.val) (W := X.unop.val) M (leOfHom g.unop) (leOfHom f.unop) i.as.unop))
    ?_ ?_ ?_
  · intro a i
    exact (transport_components (D.fixedRestriction_id M a.unop.val i.as.unop)).1
  · intro a b c f g i
    exact (transport_components (D.fixedRestriction_comp (U := c.unop.val) (V := b.unop.val) (W := a.unop.val)
      M (leOfHom g.unop) (leOfHom f.unop) i.as.unop)).1
  · intro a b c f g i
    exact (transport_components (D.fixedRestriction_comp (U := c.unop.val) (V := b.unop.val) (W := a.unop.val)
      M (leOfHom g.unop) (leOfHom f.unop) i.as.unop)).2

/-- Specialization of the coherent primitive evaluation to the actual
restriction of fixed declarations and their interpreted operations. -/
noncomputable def derivedFixedContextEvaluation :=
  (D.derivedFixedContextFamily W M).primitiveEvaluation
    (fun U => D.derivedFixedPrimitiveMode W U.unop M)

/-- The source and target of the restricted state map retain the original
interpretation index. The map uses the specified restriction/pullback square. -/
theorem derivedFixedContext_state {U V : D.SupportedFixedCtx W} (inside : U ≤ V)
    {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels V.val i M) (B : D.SelectedFixedModels V.val k M)
    (H : D.DerivedSymbols W V M f A B) :
    let P := D.derivedFixedPrimitiveMode W V M
    let Q := D.derivedFixedPrimitiveMode W U M
    Q.evaluate f _ _ (P.transportSymbols Q (D.derivedFixedContextRestriction W inside M) f A B H) =
      (D.fixedRestriction (U := U.val) (V := V.val) inside i M).map (P.evaluate f A B H) ≫
      (eqToIso (D.derivedRestriction_pullback_eq W inside M f)).hom.app B :=
  (D.derivedFixedPrimitiveMode W V M).evaluate_transport _ _ f A B H

end SHIGURE.SemanticChanges.TheoryPresentationData
end
