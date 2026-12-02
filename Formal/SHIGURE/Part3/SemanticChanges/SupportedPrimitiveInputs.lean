import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTranslationDiagrams

/-!
# Input comparisons on actual primitive declarations

Setting 7.1 and Construction 7.5 compare the inputs that occur in source
primitive declarations, evaluated on an actual target model. Internal target
programs are evaluated entirely in the target rule. Their subexpressions do
not create additional source input comparisons.

Implementation notes: support is a proposition about the source signature,
so different occurrences of one arity use the same input identification by
proof irrelevance. The identification is required only at actual target
models. The ordered-word condition retains the original epimorphism and
therefore gives uniqueness without hypotheses on sorts or carrier objects.
The earlier comparison on every arity and carrier family restricts to this
interface, while this interface supplies its own primitive readout.
-/

open CategoryTheory

universe u u' v w t₀ t₁ h₀ d₀ l

namespace SHIGURE.SemanticChanges

/-- The input profiles used by the four kinds of source primitive declaration
in Construction 7.5. Partial domain and value use one and the same profile. -/
def DeclProfile (S : Signature.{u}) (Γ : List S.SortType) : Prop :=
  (∃ f : S.Total, (S.totalArity f).inputs = Γ) ∨
  (∃ r : S.Rel, S.relInputs r = Γ) ∨
  (∃ p : S.Partial, (S.partialArity p).inputs = Γ) ∨
  (∃ q : S.Quantity, (S.quantityArity q).inputs = Γ)

namespace DeclProfile

variable {S : Signature.{u}}

/-- A total declaration supplies the support needed by its readout. -/
theorem total (f : S.Total) : DeclProfile S (S.totalArity f).inputs :=
  Or.inl ⟨f, rfl⟩

/-- A relation declaration supplies the support needed by its readout. -/
theorem relation (r : S.Rel) : DeclProfile S (S.relInputs r) :=
  Or.inr (Or.inl ⟨r, rfl⟩)

/-- A partial declaration supplies one support proof for both its domain and value. -/
theorem partialOp (p : S.Partial) : DeclProfile S (S.partialArity p).inputs :=
  Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))

/-- A quantity declaration supplies the support needed by its readout. -/
theorem quantity (q : S.Quantity) : DeclProfile S (S.quantityArity q).inputs :=
  Or.inr (Or.inr (Or.inr ⟨q, rfl⟩))

end DeclProfile

variable {S : Signature.{u}} {T : Signature.{u'}} {C : Cat.{v,w}}
variable {O₀ : Type t₀} {O₁ : Type t₁}
variable (r₀ : StructureRule.{u,v,w,t₀,h₀,d₀} S C O₀)
variable (r₁ : StructureRule.{u',v,w,t₁,h₀,d₀} T C O₁)
variable (σ : S.SortType → T.SortType)

/-- Position-preserving input identifications only on actual target models
and input profiles that occur in source declarations. The frame and its
ordered-word factorization are those of the endpoint realization rules. -/
structure SupportedInputComparison where
  sameFrame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀
  input (B : O₁) (Γ : List S.SortType) (h : DeclProfile S Γ) :
    (r₀.input Γ).obj (r₁.carrier B ∘ σ) ≅
      (PrimitiveRuleFrame.castFunctor sameFrame).obj
        ((r₁.input (Γ.map σ)).obj (r₁.carrier B))
  ordered (B : O₁) (Γ : List S.SortType) (h : DeclProfile S Γ) :
    orderedInputPresentation r₀ Γ (r₁.carrier B ∘ σ) ≫ (input B Γ h).hom =
      eqToHom (((PrimitiveRuleFrame.cast_word sameFrame ((Γ.map σ).map (r₁.carrier B))).trans
        (congrArg (orderedCarrierWord r₀)
          (List.map_map (f := σ) (g := r₁.carrier B) (l := Γ)))).symm) ≫
        (PrimitiveRuleFrame.castFunctor sameFrame).map
          (orderedInputPresentation r₁ (Γ.map σ) (r₁.carrier B))

namespace WrittenInputComparison

/-- Restrict an input comparison to source declarations and actual models.
No extension in the opposite direction is needed by the supported API. -/
def toSupported (D : WrittenInputComparison r₀ r₁ σ) :
    SupportedInputComparison r₀ r₁ σ where
  sameFrame := D.sameFrame
  input B Γ _ := D.input Γ (r₁.carrier B)
  ordered B Γ _ := D.ordered Γ (r₁.carrier B)

end WrittenInputComparison

namespace SupportedInputComparison

variable {r₀ r₁ σ}
variable (D : SupportedInputComparison r₀ r₁ σ)

/-- The actual source ordered-input epimorphism makes the supported
identification unique at each model and each declaration profile. -/
theorem input_unique (B : O₁) (Γ : List S.SortType) (h : DeclProfile S Γ)
    (g : (r₀.input Γ).obj (r₁.carrier B ∘ σ) ⟶
      (PrimitiveRuleFrame.castFunctor D.sameFrame).obj
        ((r₁.input (Γ.map σ)).obj (r₁.carrier B)))
    (hg : orderedInputPresentation r₀ Γ (r₁.carrier B ∘ σ) ≫ g =
      eqToHom (((PrimitiveRuleFrame.cast_word D.sameFrame ((Γ.map σ).map (r₁.carrier B))).trans
        (congrArg (orderedCarrierWord r₀)
          (List.map_map (f := σ) (g := r₁.carrier B) (l := Γ)))).symm) ≫
        (PrimitiveRuleFrame.castFunctor D.sameFrame).map
          (orderedInputPresentation r₁ (Γ.map σ) (r₁.carrier B))) :
    g = (D.input B Γ h).hom :=
  orderedInput_ext r₀ Γ (r₁.carrier B ∘ σ) (hg.trans (D.ordered B Γ h).symm)

/-- The input component does not depend on which declaration supports its arity. -/
theorem input_support_irrel (B : O₁) (Γ : List S.SortType)
    (h h' : DeclProfile S Γ) : D.input B Γ h = D.input B Γ h' := rfl

/-- Ordered input presentations determine the same supported identification
for any two comparisons of the given endpoint rules and sort map. -/
theorem input_eq (D' : SupportedInputComparison r₀ r₁ σ)
    (B : O₁) (Γ : List S.SortType) (h : DeclProfile S Γ) :
    D.input B Γ h = D'.input B Γ h := by
  apply Iso.ext
  exact D'.input_unique B Γ h _ (D.ordered B Γ h)

/-- The identity translation has a supported comparison, obtained by
restricting the canonical ordered identity presentation. -/
def identity (r : StructureRule S C O₀) : SupportedInputComparison r r id :=
  (WrittenInputComparison.identity r).toSupported

/-- Every supported identity comparison has the canonical component on
its actual model and used arity, by cancellation of the source epimorphism. -/
theorem identity_input (r : StructureRule S C O₀)
    (d : SupportedInputComparison r r id) (B : O₀) (Γ : List S.SortType)
    (h : DeclProfile S Γ) :
    (d.input B Γ h).hom =
      eqToHom (congrArg (fun Λ => (r.input Λ).obj (r.carrier B)) (List.map_id Γ).symm) :=
  (d.input_unique B Γ h _ ((identity r).ordered B Γ h)).symm

variable {L : PrimitiveProgramLanguage.{u',l} T}
variable (E : TargetProgramEvaluation r₁ L)

/-- Read a target term using only its supported outer source profile.
Internal term evaluation is the target evaluator's operation. -/
def readTerm (B : O₁) (Γ : List S.SortType) (h : DeclProfile S Γ)
    (s : S.SortType) (e : L.Term (Γ.map σ) (σ s)) :
    (r₀.input Γ).obj (r₁.carrier B ∘ σ) ⟶ r₀.view.obj (r₁.carrier B (σ s)) :=
  (D.input B Γ h).hom ≫
    (PrimitiveRuleFrame.castFunctor D.sameFrame).map (E.term B e) ≫
      eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame (r₁.carrier B (σ s)))

/-- Read a target predicate on its supported source input while retaining
its actual domain object and inclusion. -/
noncomputable def readPredicate (B : O₁) (Γ : List S.SortType) (h : DeclProfile S Γ)
    (p : L.Predicate (Γ.map σ)) :
    MonoOver ((r₀.input Γ).obj (r₁.carrier B ∘ σ)) :=
  reindexPredicate (D.input B Γ h).symm
    (PrimitiveRuleFrame.castPredicate D.sameFrame (E.predicate B p))

/-- Read a guarded value on the domain of the same supported predicate.
There is no second choice of domain representative for the value. -/
noncomputable def readGuarded (B : O₁) (Γ : List S.SortType) (h : DeclProfile S Γ)
    (s : S.SortType) (p : L.Predicate (Γ.map σ)) (e : L.Guarded p (σ s)) :
    (D.readPredicate E B Γ h p : r₀.Ambient) ⟶ r₀.view.obj (r₁.carrier B (σ s)) :=
  (PrimitiveRuleFrame.castFunctor D.sameFrame).map (E.guarded B e) ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame (r₁.carrier B (σ s)))

/-- Evaluate each written primitive using the support supplied by that
very declaration. Partial inclusion and value share the partial support. -/
noncomputable def diagram (w : WrittenPrimitivePrograms L σ) (B : O₁) :
    PrimitiveDiagram r₀ (r₁.carrier B ∘ σ) where
  total f := D.readTerm E B _ (DeclProfile.total f) _ (w.total f)
  quantity q := D.readTerm E B _ (DeclProfile.quantity q) _ (w.quantity q)
  relation r := D.readPredicate E B _ (DeclProfile.relation r) (w.relation r)
  domain p := D.readPredicate E B _ (DeclProfile.partialOp p) (w.domain p)
  partialValue p := D.readGuarded E B _ (DeclProfile.partialOp p) _ (w.domain p) (w.partialValue p)

/-- The total projection reads the written total term at its declared support. -/
theorem diagram_total (w : WrittenPrimitivePrograms L σ) (B : O₁) (f : S.Total) :
    (D.diagram E w B).total f =
      D.readTerm E B _ (DeclProfile.total f) _ (w.total f) := rfl

/-- The relation projection reads the written formula at its declared support. -/
theorem diagram_relation (w : WrittenPrimitivePrograms L σ) (B : O₁) (r : S.Rel) :
    (D.diagram E w B).relation r =
      D.readPredicate E B _ (DeclProfile.relation r) (w.relation r) := rfl

/-- The quantity projection reads the written term at its declared support. -/
theorem diagram_quantity (w : WrittenPrimitivePrograms L σ) (B : O₁) (q : S.Quantity) :
    (D.diagram E w B).quantity q =
      D.readTerm E B _ (DeclProfile.quantity q) _ (w.quantity q) := rfl

/-- The supported diagram has the actual read predicate as its partial
domain, so later domain identifications also type its value comparison. -/
theorem diagram_domain (w : WrittenPrimitivePrograms L σ) (B : O₁) (p : S.Partial) :
    (D.diagram E w B).domain p =
      D.readPredicate E B _ (DeclProfile.partialOp p) (w.domain p) := rfl

/-- The partial value projection uses exactly the guarded value read on
that domain, as required in Construction 7.5. -/
theorem diagram_partialValue (w : WrittenPrimitivePrograms L σ) (B : O₁) (p : S.Partial) :
    (D.diagram E w B).partialValue p =
      D.readGuarded E B _ (DeclProfile.partialOp p) _ (w.domain p) (w.partialValue p) := rfl

end SupportedInputComparison

namespace WrittenInputComparison

variable {r₀ r₁ σ} {L : PrimitiveProgramLanguage.{u',l} T}

/-- Restriction of the earlier API computes the same primitive diagram.
This connects old clients to the supported readout without requiring an
input identification outside their declaration profiles. -/
theorem toSupported_diagram (D : WrittenInputComparison r₀ r₁ σ)
    (E : TargetProgramEvaluation r₁ L) (w : WrittenPrimitivePrograms L σ) (B : O₁) :
    (D.toSupported).diagram E w B = D.diagram E w B := rfl

end WrittenInputComparison

/-- Primitive pullback agreement using actual-model, declaration-supported
inputs. This is the pointwise agreement clause of Setting 7.1; the
independent target evaluator is supplied by the realization's semantics. -/
def SupportedPrimitivePullbackAgreement
    (D : SupportedInputComparison r₀ r₁ σ) {L : PrimitiveProgramLanguage.{u',l} T}
    (E : TargetProgramEvaluation r₁ L) (P : r₁.Category ⥤ r₀.Category)
    (carrierEq : ∀ (B : r₁.Category) s, r₀.carrier (P.obj B) s = r₁.carrier B (σ s))
    (w : WrittenPrimitivePrograms L σ) :=
  ∀ B : r₁.Category, PrimitiveDiagramAgreement r₀
    (PrimitiveDiagram.reindex r₀ (funext (carrierEq B)) (primitiveAt r₀ (P.obj B)))
      (D.diagram E w B)

end SHIGURE.SemanticChanges
