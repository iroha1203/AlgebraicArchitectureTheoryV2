import Formal.SHIGURE.Part3.SemanticChanges.ComparisonSyntax
import Formal.SHIGURE.Part3.SemanticChanges.OrderedPrimitiveInputs

/-!
# Primitive diagrams of written translations

Setting 7.1 evaluates the chosen replacement programs in the target model.
The syntax and interpreter below refer only to that endpoint. A realization
reads the resulting arrows and predicates in the presentation of the source
arity. Agreement with the actual theory pullback is then a condition on
individual primitive diagrams.
-/

open CategoryTheory

universe u u' v w t₀ t₁ h₀ d₀ l

namespace SHIGURE.SemanticChanges

variable {S : Signature.{u}} {T : Signature.{u'}} {C : Cat.{v,w}}
variable {O₀ : Type t₀} {O₁ : Type t₁}
variable (r₀ : StructureRule.{u,v,w,t₀,h₀,d₀} S C O₀)
variable (r₁ : StructureRule.{u',v,w,t₁,h₀,d₀} T C O₁)

/-- Primitive arrows and predicate inclusions on one named carrier family. -/
structure PrimitiveDiagram (X : S.SortType → C) where
  total (f : S.Total) : (r₀.input (S.totalArity f).inputs).obj X ⟶
    r₀.view.obj (X (S.totalArity f).output)
  relation (r : S.Rel) : MonoOver ((r₀.input (S.relInputs r)).obj X)
  domain (p : S.Partial) : MonoOver ((r₀.input (S.partialArity p).inputs).obj X)
  partialValue (p : S.Partial) :
    (domain p : r₀.Ambient) ⟶ r₀.view.obj (X (S.partialArity p).output)
  quantity (q : S.Quantity) : (r₀.input (S.quantityArity q).inputs).obj X ⟶
    r₀.view.obj (X (S.quantityArity q).output)

/-- Read all five pieces from the specified structure rule. -/
def primitiveAt (A : O₀) : PrimitiveDiagram r₀ (r₀.carrier A) where
  total := r₀.total A
  relation := r₀.relation A
  domain := r₀.domain A
  partialValue := r₀.partialValue A
  quantity := r₀.quantity A

/-- Change the index of an entire dependent primitive diagram. -/
def PrimitiveDiagram.reindex {X Y : S.SortType → C} (p : X = Y)
    (D : PrimitiveDiagram r₀ X) : PrimitiveDiagram r₀ Y := p ▸ D

/-- Canonical presentation of a predicate over an isomorphic input. The
underlying domain is retained, including its maps to partial-value outputs. -/
noncomputable def reindexPredicate {D : Type d₀} [Category.{h₀} D] {X Y : D}
    (i : X ≅ Y) (p : MonoOver X) : MonoOver Y :=
  MonoOver.mk (p.arrow ≫ i.hom)

/-- The inclusion into the new input is the old inclusion followed by the
given input identification. -/
theorem reindexPredicate_arrow {D : Type d₀} [Category.{h₀} D] {X Y : D}
    (i : X ≅ Y) (p : MonoOver X) :
    (reindexPredicate i p).arrow = p.arrow ≫ i.hom := rfl

/-- A chosen identification of two representatives of the same subobject. -/
structure PredicateIdentification {D : Type d₀} [Category.{h₀} D] {X : D} (p q : MonoOver X) where
  iso : (p : D) ≅ (q : D)
  inclusion : iso.hom ≫ q.arrow = p.arrow

/-- A mode's actual target syntax with its primitive constructors. The
guard for a partial program occurs in its type. Total programs can carry
their proof of totality in the syntax type chosen by the mode. -/
structure PrimitiveProgramLanguage (T : Signature.{u}) where
  Term : List T.SortType → T.SortType → Type l
  Predicate : List T.SortType → Type l
  Guarded {Γ : List T.SortType} : Predicate Γ → T.SortType → Type l
  total (f : T.Total) : Term (T.totalArity f).inputs (T.totalArity f).output
  quantity (q : T.Quantity) : Term (T.quantityArity q).inputs (T.quantityArity q).output
  relation (r : T.Rel) : Predicate (T.relInputs r)
  domain (p : T.Partial) : Predicate (T.partialArity p).inputs
  partialValue (p : T.Partial) : Guarded (domain p) (T.partialArity p).output

variable (L : PrimitiveProgramLanguage.{u',l} T)

/-- Evaluation of the actual program types in the target diagram category.
Every primitive constructor has a computation law against the actual target
rule. In particular there is only one evaluator for each program type. -/
structure TargetProgramEvaluation where
  term (B : O₁) {Γ s} : L.Term Γ s →
    ((r₁.input Γ).obj (r₁.carrier B) ⟶ r₁.view.obj (r₁.carrier B s))
  predicate (B : O₁) {Γ} : L.Predicate Γ → MonoOver ((r₁.input Γ).obj (r₁.carrier B))
  guarded (B : O₁) {Γ s} {p : L.Predicate Γ} :
    L.Guarded p s → ((predicate B p : r₁.Ambient) ⟶ r₁.view.obj (r₁.carrier B s))
  total_eval (B : O₁) (f : T.Total) : term B (L.total f) = r₁.total B f
  quantity_eval (B : O₁) (q : T.Quantity) : term B (L.quantity q) = r₁.quantity B q
  relation_eval (B : O₁) (r : T.Rel) : PredicateIdentification (predicate B (L.relation r)) (r₁.relation B r)
  domain_eval (B : O₁) (p : T.Partial) : PredicateIdentification (predicate B (L.domain p)) (r₁.domain B p)
  guarded_eval (B : O₁) (p : T.Partial) : guarded B (L.partialValue p) =
    (domain_eval B p).iso.hom ≫ r₁.partialValue B p

variable (σ : S.SortType → T.SortType)

/-- Replacements on the source declarations, retaining the target program
itself and the guard that types each partial value. -/
structure WrittenPrimitivePrograms where
  total (f : S.Total) : L.Term ((S.totalArity f).inputs.map σ) (σ (S.totalArity f).output)
  quantity (q : S.Quantity) : L.Term ((S.quantityArity q).inputs.map σ) (σ (S.quantityArity q).output)
  relation (r : S.Rel) : L.Predicate ((S.relInputs r).map σ)
  domain (p : S.Partial) : L.Predicate ((S.partialArity p).inputs.map σ)
  partialValue (p : S.Partial) : L.Guarded (domain p) (σ (S.partialArity p).output)

section FixedNames

variable {U : Signature.{u}} {O₂ : Type t₁}
variable (target : StructureRule.{u,v,w,t₁,h₀,d₀} U C O₂) (τ : S.SortType → U.SortType)

/-- Strict agreement of the carriers at the two named embeddings of each
fixed declaration in independently chosen endpoints. -/
def NamedFixedCarrierAgreement (sh : SharedSignature S U) : Prop :=
  ∀ (A : O₀) (B : O₂) a, r₀.carrier A (sh.left.onSort a) = target.carrier B (sh.right.onSort a)

/-- Align the fixed component by the name equality of the actual permitted
sort translation. A coincidence of carrier objects cannot establish it. -/
theorem namedFixedCarrier_component (sh : SharedSignature S U)
    (names : sh.FixesSorts τ) (fixed : NamedFixedCarrierAgreement r₀ target sh)
    (A : O₀) (B : O₂) (s : S.SortType) (hs : s ∈ Set.range sh.left.onSort) :
    r₀.carrier A s = target.carrier B (τ s) := by
  obtain ⟨a, rfl⟩ := hs
  exact (fixed A B a).trans (congrArg (target.carrier B) (names a).symm)

end FixedNames

/-- Agreement of individual structures. The inclusion and value of a partial
operation are read on the very same identified domain. -/
structure PrimitiveDiagramAgreement {X : S.SortType → C} (A B : PrimitiveDiagram r₀ X) where
  total (f : S.Total) : A.total f = B.total f
  relation (r : S.Rel) : PredicateIdentification (A.relation r) (B.relation r)
  domain (p : S.Partial) : PredicateIdentification (A.domain p) (B.domain p)
  partialValue (p : S.Partial) : (domain p).iso.hom ≫ B.partialValue p = A.partialValue p
  quantity (q : S.Quantity) : A.quantity q = B.quantity q

/-- Strict evaluation identities supply all primitive agreements. -/
def PrimitiveDiagramAgreement.ofEq {X : S.SortType → C} {A B : PrimitiveDiagram r₀ X}
    (p : A = B) : PrimitiveDiagramAgreement r₀ A B := by
  subst B
  exact ⟨fun _ => rfl, fun _ => ⟨Iso.refl _, Category.id_comp _⟩,
    fun _ => ⟨Iso.refl _, Category.id_comp _⟩, fun _ => Category.id_comp _, fun _ => rfl⟩

/-- The part of an endpoint rule belonging to the fixed realization mode.
The ordered word is retained here so that transport along frame equality
computes on it even for two different endpoint signatures. -/
structure PrimitiveRuleFrame (C : Cat.{v,w}) where
  Ambient : Cat.{h₀,d₀}
  view : C ⥤ Ambient
  monoidal : MonoidalCategory Ambient
  word : List C → Ambient

/-- Extract the frame from an actual rule. The word is always computed
by its original unit and ordered tensor constructors. -/
def primitiveRuleFrame : PrimitiveRuleFrame C where
  Ambient := r₀.Ambient
  view := r₀.view
  monoidal := r₀.monoidal
  word := orderedCarrierWord r₀

namespace PrimitiveRuleFrame

variable {F G : PrimitiveRuleFrame.{v,w,h₀,d₀} C}

/-- Express a diagram in the same fixed mode at the other endpoint. -/
def castFunctor (e : F = G) : F.Ambient ⥤ G.Ambient := by
  cases e
  exact 𝟭 _

/-- Transport retains the displayed object of each carrier. -/
theorem cast_view (e : F = G) (X : C) :
    (castFunctor e).obj (F.view.obj X) = G.view.obj X := by
  cases e
  rfl

/-- Transport retains the full ordered word of carrier objects. -/
theorem cast_word (e : F = G) (xs : List C) :
    (castFunctor e).obj (F.word xs) = G.word xs := by
  cases e
  rfl

/-- Retain the actual predicate object and inclusion when expressing a
target diagram in the source frame. -/
noncomputable def castPredicate (e : F = G) {X : F.Ambient} (p : MonoOver X) :
    MonoOver ((castFunctor e).obj X) := by
  letI : Mono ((castFunctor e).map p.arrow) := by
    cases e
    exact p.mono
  exact MonoOver.mk ((castFunctor e).map p.arrow)

end PrimitiveRuleFrame

/-- Identification of the interpreted inputs inside one realization mode.
The ordered-word equation is the required factorization. Its left side
uses the existing source-rule quotient, which is epi. -/
structure WrittenInputComparison where
  sameFrame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀
  input (Γ : List S.SortType) (A : T.SortType → C) :
    (r₀.input Γ).obj (A ∘ σ) ≅
      (PrimitiveRuleFrame.castFunctor sameFrame).obj ((r₁.input (Γ.map σ)).obj A)
  ordered (Γ : List S.SortType) (A : T.SortType → C) :
    orderedInputPresentation r₀ Γ (A ∘ σ) ≫ (input Γ A).hom =
      eqToHom (((PrimitiveRuleFrame.cast_word sameFrame ((Γ.map σ).map A)).trans
        (congrArg (orderedCarrierWord r₀) (List.map_map (f := σ) (g := A) (l := Γ)))).symm) ≫
        (PrimitiveRuleFrame.castFunctor sameFrame).map (orderedInputPresentation r₁ (Γ.map σ) A)

variable (D : WrittenInputComparison r₀ r₁ σ)

namespace WrittenInputComparison

variable {r₀ r₁ σ L}

/-- Two input maps computing the same ordered word coincide. -/
theorem input_unique (Γ : List S.SortType) (A : T.SortType → C)
    (g : (r₀.input Γ).obj (A ∘ σ) ⟶
      (PrimitiveRuleFrame.castFunctor D.sameFrame).obj ((r₁.input (Γ.map σ)).obj A))
    (hg : orderedInputPresentation r₀ Γ (A ∘ σ) ≫ g =
      eqToHom (((PrimitiveRuleFrame.cast_word D.sameFrame ((Γ.map σ).map A)).trans
        (congrArg (orderedCarrierWord r₀) (List.map_map (f := σ) (g := A) (l := Γ)))).symm) ≫
        (PrimitiveRuleFrame.castFunctor D.sameFrame).map (orderedInputPresentation r₁ (Γ.map σ) A)) :
    g = (D.input Γ A).hom :=
  orderedInput_ext r₀ Γ (A ∘ σ) (hg.trans (D.ordered Γ A).symm)

/-- The distinguished map on a context retyped by equality computes the
same ordered word. This includes nullary inputs and all repeated positions. -/
private theorem orderedInput_cast (r : StructureRule S C O₀) (A : S.SortType → C)
    {Γ Δ : List S.SortType} (h : Γ = Δ) :
    orderedInputPresentation r Γ A ≫ eqToHom (congrArg (fun Λ => (r.input Λ).obj A) h) =
      eqToHom (congrArg (fun Λ => orderedCarrierWord r (Λ.map A)) h) ≫
        orderedInputPresentation r Δ A := by
  subst Δ
  simp

/-- Canonical input comparison for a rule with itself at the identity
sort translation. The independent factorization condition holds by
transport of the same ordered input presentation. -/
def identity (r : StructureRule S C O₀) : WrittenInputComparison r r id where
  sameFrame := rfl
  input Γ A := eqToIso (congrArg (fun Λ => (r.input Λ).obj A) (List.map_id Γ).symm)
  ordered Γ A := orderedInput_cast r A (List.map_id Γ).symm

/-- Even if a different witness is proposed, the identity translation on
the same input frame has exactly this position-preserving component. -/
theorem identity_input (r : StructureRule S C O₀) (d : WrittenInputComparison r r id)
    (Γ : List S.SortType) (A : S.SortType → C) :
    (d.input Γ A).hom = eqToHom (congrArg (fun Λ => (r.input Λ).obj A) (List.map_id Γ).symm) :=
  (d.input_unique Γ A _ ((identity r).ordered Γ A)).symm

variable (E : TargetProgramEvaluation r₁ L)

/-- Read the independent target evaluation on its ordered argument positions. -/
def readTerm (B : O₁) (Γ : List S.SortType) (s : S.SortType) (e : L.Term (Γ.map σ) (σ s)) :
    (r₀.input Γ).obj (r₁.carrier B ∘ σ) ⟶ r₀.view.obj (r₁.carrier B (σ s)) :=
  (D.input Γ (r₁.carrier B)).hom ≫ (PrimitiveRuleFrame.castFunctor D.sameFrame).map (E.term B e) ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame (r₁.carrier B (σ s)))

/-- The target formula determines the actual domain, including its object.
Only its inclusion into the ordered input changes. -/
noncomputable def readPredicate (B : O₁) (Γ : List S.SortType) (p : L.Predicate (Γ.map σ)) :
    MonoOver ((r₀.input Γ).obj (r₁.carrier B ∘ σ)) :=
  reindexPredicate (D.input Γ (r₁.carrier B)).symm
    (PrimitiveRuleFrame.castPredicate D.sameFrame (E.predicate B p))

/-- The value is read on the same domain object used for the predicate. -/
noncomputable def readGuarded (B : O₁) (Γ : List S.SortType) (s : S.SortType)
    (p : L.Predicate (Γ.map σ)) (e : L.Guarded p (σ s)) :
    (D.readPredicate E B Γ p : r₀.Ambient) ⟶ r₀.view.obj (r₁.carrier B (σ s)) :=
  (PrimitiveRuleFrame.castFunctor D.sameFrame).map (E.guarded B e) ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame (r₁.carrier B (σ s)))

/-- Written primitive replacements evaluated solely in the independent
target. This construction is independent of the proposed pullback. -/
noncomputable def diagram (w : WrittenPrimitivePrograms L σ) (B : O₁) :
    PrimitiveDiagram r₀ (r₁.carrier B ∘ σ) where
  total f := D.readTerm E B _ _ (w.total f)
  quantity q := D.readTerm E B _ _ (w.quantity q)
  relation r := D.readPredicate E B _ (w.relation r)
  domain p := D.readPredicate E B _ (w.domain p)
  partialValue p := D.readGuarded E B _ _ (w.domain p) (w.partialValue p)

end WrittenInputComparison

/-- Setting 7.1's primitive evaluation clause for the actual theory
functor and the selected replacement programs. -/
def PrimitivePullbackAgreement (E : TargetProgramEvaluation r₁ L) (P : r₁.Category ⥤ r₀.Category)
    (carrierEq : ∀ (B : r₁.Category) s, r₀.carrier (P.obj B) s = r₁.carrier B (σ s))
    (w : WrittenPrimitivePrograms L σ) :=
  ∀ B : r₁.Category, PrimitiveDiagramAgreement r₀
    (PrimitiveDiagram.reindex r₀ (funext (carrierEq B)) (primitiveAt r₀ (P.obj B))) (D.diagram E w B)

end SHIGURE.SemanticChanges
