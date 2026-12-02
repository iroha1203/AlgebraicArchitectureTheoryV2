import Formal.SHIGURE.Part3.SemanticChanges.SupportedPrimitiveInputs
import Formal.SHIGURE.Part3.SemanticChanges.StageValueSemantics

/-!
# Reading the source ordered input in the target realization frame

The source input for a literal translated program is presented by the
source rule's specified word morphism. Transport across the common frame
retains the order and the sorts of every position of the translation.
-/

open CategoryTheory

universe u v w t₀ t₁ h d

namespace SHIGURE.SemanticChanges

open ProgramTerm

namespace PrimitiveRuleFrame

variable {C : Cat.{v,w}} {F G : PrimitiveRuleFrame.{v,w,h,d} C}

/-- Express a generalized-value computation back in the frame of its source input. -/
def returnStageValue (e : F = G) (X : G.Ambient) (s : C) :
    StageValue ((castFunctor e.symm).obj X) (F.view.obj s) → StageValue X (G.view.obj s) := by
  cases e
  exact id

/-- Express the sieve on the same actual input back in the source frame. -/
def returnSieve (e : F = G) (X : G.Ambient) : Sieve ((castFunctor e.symm).obj X) → Sieve X := by
  cases e
  exact id

/-- Transport across an equality of frames preserves the specified epi. -/
theorem cast_map_epi (e : F = G) {X Y : F.Ambient} (f : X ⟶ Y) [Epi f] :
    Epi ((castFunctor e).map f) := by
  cases e
  change Epi f
  infer_instance

/-- Place an input comparison in the target frame where the original term runs. -/
def targetIso (e : F = G) {X : G.Ambient} {Y : F.Ambient} (i : X ≅ (castFunctor e).obj Y) :
    (castFunctor e.symm).obj X ≅ Y := by
  cases e
  exact i

/-- The equality for the ordered word can be read in either of the two equal frames. -/
theorem targetIso_square (e : F = G) {Wt Y : F.Ambient} {Ws X : G.Ambient}
    (u : (castFunctor e).obj Wt = Ws) (v : (castFunctor e.symm).obj Ws = Wt)
    (a : Ws ⟶ X) (b : Wt ⟶ Y) (i : X ≅ (castFunctor e).obj Y)
    (h : a ≫ i.hom = eqToHom u.symm ≫ (castFunctor e).map b) :
    (eqToHom v.symm ≫ (castFunctor e.symm).map a) ≫ (targetIso e i).hom = b := by
  cases e
  change Wt = Ws at u
  subst Ws
  change a ≫ i.hom = 𝟙 _ ≫ b at h
  change (𝟙 _ ≫ a) ≫ i.hom = b
  simpa only [Category.id_comp] using h

end PrimitiveRuleFrame

namespace CanonicalPrimitive

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S C O₀} {r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁}

/-- The source's own presentation expressed at the literal target sort positions. -/
def sourceWord (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀) (σ : S.SortType → T.SortType)
    (B : O₁) (Γ : List S.SortType) :
    orderedCarrierWord r₁ ((Γ.map σ).map (r₁.carrier B)) ⟶
      (PrimitiveRuleFrame.castFunctor frame.symm).obj ((r₀.input Γ).obj (r₁.carrier B ∘ σ)) :=
  eqToHom (((PrimitiveRuleFrame.cast_word frame.symm (Γ.map (r₁.carrier B ∘ σ))).trans
    (congrArg (orderedCarrierWord r₁) (List.map_map (f := σ) (g := r₁.carrier B) (l := Γ)).symm)).symm) ≫
    (PrimitiveRuleFrame.castFunctor frame.symm).map (orderedInputPresentation r₀ Γ (r₁.carrier B ∘ σ))

instance sourceWord_epi (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀) (σ : S.SortType → T.SortType)
    (B : O₁) (Γ : List S.SortType) : Epi (sourceWord frame σ B Γ) := by
  letI := orderedInputPresentation_epi r₀ Γ (r₁.carrier B ∘ σ)
  letI := PrimitiveRuleFrame.cast_map_epi frame.symm (orderedInputPresentation r₀ Γ (r₁.carrier B ∘ σ))
  unfold sourceWord
  infer_instance

/-- On an aligned profile the original source view sends every ordered input to the
same target tuple as its actual target presentation. -/
theorem sourceWord_toTarget {σ : S.SortType → T.SortType} (c : SupportedInputComparison r₀ r₁ σ)
    (B : O₁) (Γ : List S.SortType) (used : DeclProfile S Γ) :
    sourceWord c.sameFrame σ B Γ ≫ (PrimitiveRuleFrame.targetIso c.sameFrame (c.input B Γ used)).hom =
      orderedInputPresentation r₁ (Γ.map σ) (r₁.carrier B) :=
  PrimitiveRuleFrame.targetIso_square c.sameFrame
    ((PrimitiveRuleFrame.cast_word c.sameFrame ((Γ.map σ).map (r₁.carrier B))).trans
      (congrArg (orderedCarrierWord r₀) (List.map_map (f := σ) (g := r₁.carrier B) (l := Γ))))
    ((PrimitiveRuleFrame.cast_word c.sameFrame.symm (Γ.map (r₁.carrier B ∘ σ))).trans
      (congrArg (orderedCarrierWord r₁) (List.map_map (f := σ) (g := r₁.carrier B) (l := Γ)).symm))
    _ _ _ (c.ordered B Γ used)

end CanonicalPrimitive

end SHIGURE.SemanticChanges
