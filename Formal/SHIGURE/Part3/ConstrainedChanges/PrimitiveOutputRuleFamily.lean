import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeAdmissibleRuleFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.VariableNativeRuleRecords

/-! # Typed rules with primitive output records

Definition 8.1 singles out one output type among arbitrary auxiliary types.
The option index makes the output data, their comparison category, and their
independent membership test compute directly. Parameters, domains and
interpretations remain available at every arity and result type. In the
native semantics, Proposition 8.2 consequently extracts a model morphism from
the very functions returned by a closed rule expression. Comparisons of
expressions act on the original witnesses attached to those functions.
-/

universe g v u j hj b h q hq m hm

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveOutputRules

open CategoryTheory PrimitiveRecords NativeRuleRecords

/-- Rule symbols and their input and result sorts with one distinguished output sort. -/
structure Shape where
  /-- The types of data other than the distinguished record type. -/
  Aux : Type g
  /-- The rule symbols of Definition 8.1. -/
  Rule : Type g
  /-- The number of inputs to each rule, possibly zero. -/
  arity : Rule → ℕ
  /-- An input may be another record or a value of an auxiliary type. -/
  input : (r : Rule) → Fin (arity r) → Option Aux
  /-- The output of a subexpression may itself have an auxiliary type. -/
  result : Rule → Option Aux

/-- Install the distinguished record sort in the original rule syntax. -/
abbrev Shape.ruleShape (G : Shape) : RuleShape where
  TypeName := Option G.Aux
  outputType := none
  Rule := G.Rule
  arity := G.arity
  inputType := G.input
  resultType := G.result

/-- The data of each sort, before the semantic conditions have been tested. -/
abbrev Values {Aux : Type g} (Out : Type v) (aux : Aux → Type v) : Option Aux → Type v
  | none => Out
  | some t => aux t

/-- Partial operations on the actual data of each sort of Definition 8.1. -/
structure Operations (G : Shape) (Out : Type v) (aux : G.Aux → Type v) where
  /-- Rule parameters are separate from the interpretation's input data. -/
  Parameter : G.Rule → Type v
  /-- The domain in which the chosen rule application has a value. -/
  domain (r : G.Rule) : Set (Parameter r × ((k : Fin (G.arity r)) → Values Out aux (G.input r k)))
  /-- Evaluate the partial interpretation at a parameter and a defined tuple. -/
  interpret (r : G.Rule) : domain r → Values Out aux (G.result r)

variable {G : Shape} {Out : Type v} {aux : G.Aux → Type v}

/-- Enter the recursive rule evaluator with exactly the chosen primitive data. -/
abbrev Operations.rules (O : Operations G Out aux) : RuleData G.ruleShape where
  Data := Values Out aux
  Parameter := O.Parameter
  domain := O.domain
  interpret := O.interpret

/-- Extend independent output and auxiliary tests over all the rule sorts. -/
abbrev Operations.predicates (O : Operations G Out aux) (allowed : Set Out)
    (auxAllowed : ∀ t, Set (aux t)) : AdmissibleData O.rules
  | none => allowed
  | some t => auxAllowed t

section Native

variable {S T : Theory.{u}} (i : Interpretation S T) (J : NativeDecorations.{u,j,hj} i)
  (extra : Raw J → Prop)
  {data : G.Aux → Type (max (u + 1) j)}
  (O : Operations G (Raw J) data) (auxAllowed : ∀ t, Set (data t))

/-- The independent native output test is fixed by the two written theories and
the recorded graph and formula evaluations, together with the specified extra condition. -/
abbrev nativePredicates : AdmissibleData O.rules :=
  O.predicates (Q (tests i J extra)) auxAllowed

/-- Membership of any output, also an output with no generating expression, reads
both written Laws and preservation at every translated primitive. -/
theorem native_output_mem_iff (x : Raw J) :
    x ∈ nativePredicates i J extra O auxAllowed none ↔
      S.Holds (rawChange i J x).X ∧ T.Holds (rawChange i J x).Y ∧
        (rawChange i J x).rawPrimitivePreserves ∧ extra x := Iff.rfl

variable (sound : LocallySound O.rules (nativePredicates i J extra O auxAllowed))

include sound in
/-- A defined closed output expression discharges the actual independent tests
by Proposition 8.2, including the translated operations and partial domains. -/
theorem candidate_native_admissible (e : RuleCandidate O.rules none) :
    (rawChange i J e.eval).admissible (extra e.eval) :=
  e.admissible (nativePredicates i J extra O auxAllowed) sound

/-- Evaluate a candidate directly in the full subcategory of primitive records. -/
def candidateRecord (e : RuleCandidate O.rules none) : Adm (tests i J extra) :=
  ⟨e.eval, candidate_native_admissible i J extra O auxAllowed sound e⟩

/-- The original translated state map produced by a candidate is a lawful arrow
in the total category of models. -/
def candidateChange (e : RuleCandidate O.rules none) :=
  totalState i J extra (candidateRecord i J extra O auxAllowed sound e)

/-- Read back the original word translation of an evaluated candidate in the total category. -/
theorem candidateChange_base (e : RuleCandidate O.rules none) :
    (candidateChange i J extra O auxAllowed sound e).base = Theory.ofInterpretation i := rfl

/-- Read back each original state function from the lawful arrow of an evaluated candidate. -/
theorem candidateChange_onSort (e : RuleCandidate O.rules none) (s : S.signature.SortType)
    (a : ((left J).obj e.eval).carrier s) :
    (candidateChange i J extra O auxAllowed sound e).fiber.hom.onSort s a =
      state J e.eval s a := rfl

variable (P : RulePresentation O.rules) (relations : RelationsSound P)

/-- The quotient evaluation of Proposition 8.2 takes values in the same actual
full subcategory on which the native lawful state is constructed. -/
abbrev nativeEvaluation : SyntaxGroupoid P ⥤ Adm (tests i J extra) :=
  evaluationFunctor P (nativePredicates i J extra O auxAllowed) sound relations

/-- The actual record of quotient evaluation is the candidate's original value. -/
theorem nativeEvaluation_obj (x : SyntaxGroupoid P) :
    (nativeEvaluation i J extra O auxAllowed sound P relations).obj x =
      candidateRecord i J extra O auxAllowed sound x.as.as.candidate := rfl

/-- Every quotient word compares its original endpoint structures by a square
commuting with the extracted lawful model map. -/
theorem nativeEvaluation_square {x y : SyntaxGroupoid P} (f : x ⟶ y) :
    let ev := nativeEvaluation i J extra O auxAllowed sound P relations
    (sourceModel i J extra).map (ev.map f) ≫ modelState i J extra (ev.obj y) =
      modelState i J extra (ev.obj x) ≫ i.pullback.map ((targetModel i J extra).map (ev.map f)) :=
  modelState_square i J extra _

/-- A quotient comparison retains the actual transport morphism of the chosen
fixed declarations and witnesses over its two primitive endpoint comparisons. -/
def nativeEvaluationDecoration {x y : SyntaxGroupoid P} (f : x ⟶ y) :=
  decorationComparison J ((nativeEvaluation i J extra O auxAllowed sound P relations).map f).hom

end Native

section Transport

open SHIGURE.SemanticChanges

variable {B : Type b} [Category.{h} B]
  (R : Pseudofunctor (LocallyDiscrete B) Cat.{hq,q})
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{hm,m})

/-- Transport a specified endpoint readout. These equations use the original
record and model unit and composition comparisons, at one endpoint at a time. -/
structure EndpointTransport (E : ∀ a : B, R.obj ⟨a⟩ ⥤ F.obj ⟨a⟩) where
  /-- Identify the transported endpoint with the transport of the original endpoint. -/
  iso {a b : B} (f : a ⟶ b) (x : R.obj ⟨a⟩) :
    (E b).obj ((R.map f.toLoc).toFunctor.obj x) ≅ (F.map f.toLoc).toFunctor.obj ((E a).obj x)
  /-- A comparison of records induces a commuting square at this endpoint. -/
  naturality {a b : B} (f : a ⟶ b) {x y : R.obj ⟨a⟩} (t : x ⟶ y) :
    (E b).map ((R.map f.toLoc).toFunctor.map t) ≫ (iso f y).hom =
      (iso f x).hom ≫ (F.map f.toLoc).toFunctor.map ((E a).map t)
  /-- The endpoint comparison on an identity agrees with the given unit transports. -/
  unit (a : B) (x : R.obj ⟨a⟩) :
    (iso (𝟙 a) x).hom ≫ (Cat.Hom.toNatIso (F.mapId ⟨a⟩)).hom.app ((E a).obj x) =
      (E a).map ((Cat.Hom.toNatIso (R.mapId ⟨a⟩)).hom.app x)
  /-- Successive changes of base use the given composite transports at this endpoint. -/
  composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : R.obj ⟨a⟩) :
    (iso (f ≫ g) x).hom ≫ (Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).hom.app ((E a).obj x) =
      (E c).map ((Cat.Hom.toNatIso (R.mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (iso g ((R.map f.toLoc).toFunctor.obj x)).hom ≫ (F.map g.toLoc).toFunctor.map (iso f x).hom

variable (D : ∀ a : B, R.obj ⟨a⟩ ⥤ ChangeGroupoid (F.obj ⟨a⟩))

/-- Source projection for Definition 8.1. Reading the left model of the specified change supplies
the source comparison in the transported state square. -/
abbrev leftEndpoint (a : B) := D a ⋙ Core.inclusion _ ⋙ Arrow.leftFunc

/-- Target projection for Definition 8.1. Reading the right model of the specified change supplies
the target comparison used after the transported state map. -/
abbrev rightEndpoint (a : B) := D a ⋙ Core.inclusion _ ⋙ Arrow.rightFunc

variable (L : EndpointTransport R F (leftEndpoint R F D))
  (K : EndpointTransport R F (rightEndpoint R F D))

/-- The transported carrier square is tested on the record's own state morphism. -/
abbrev StateSquare := ∀ {a b : B} (f : a ⟶ b) (x : R.obj ⟨a⟩),
  (L.iso f x).hom ≫ (F.map f.toLoc).toFunctor.map ((D a).obj x).of.hom =
    ((D b).obj ((R.map f.toLoc).toFunctor.obj x)).of.hom ≫ (K.iso f x).hom

variable (square : StateSquare R F D L K)

/-- Combine the two original endpoint comparisons into an invertible state square. -/
def transportIso {a b : B} (f : a ⟶ b) :
    (R.map f.toLoc).toFunctor ⋙ D b ≅ D a ⋙ ((changeFamily F).map f.toLoc).toFunctor :=
  NatIso.ofComponents (fun x =>
    Core.isoMk (Arrow.isoMk (L.iso f x) (K.iso f x) (square f x))) (by
      intro x y t
      apply Core.hom_ext
      exact Arrow.hom_ext _ _ (L.naturality f t) (K.naturality f t))

/-- The unit and composition of the full state comparison are the two endpoint
equations. This works for arbitrary weak coefficient and context transports. -/
def changeComparison : FamilyComparison R (changeFamily F) where
  app := D
  naturality f := transportIso R F D L K square f
  unit := by
    intro a x
    apply Core.hom_ext
    apply Arrow.hom_ext
    · change (L.iso (𝟙 a) x).hom ≫ (_ ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact L.unit a x
    · change (K.iso (𝟙 a) x).hom ≫ (_ ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact K.unit a x
  composition := by
    intro a b c f g x
    apply Core.hom_ext
    apply Arrow.hom_ext
    · change (L.iso (f ≫ g) x).hom ≫ (_ ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact L.composition f g x
    · change (K.iso (f ≫ g) x).hom ≫ (_ ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact K.composition f g x

end Transport

section NativeFamily

open SHIGURE.SemanticChanges

variable {B : Type b} [Category.{h} B]

/-- In set semantics coefficient extension leaves the ambient total model category fixed. -/
def setModelFamily (B : Type b) [Category.{h} B] :=
  ((Functor.const B).obj (Cat.of TotalModel.{u})).toPseudoFunctor'

variable {S T : B → Theory.{u}} {i : ∀ a, Interpretation (S a) (T a)}
  {J : ∀ a, NativeDecorations.{u,j,hj} (i a)} {extra : ∀ a, Raw (J a) → Prop}
  {data : B → G.Aux → Type (max (u + 1) j)}
  {O : ∀ a, Operations G (Raw (J a)) (data a)} {auxAllowed : ∀ a t, Set (data a t)}
  {P : ∀ a : B, RulePresentation (O a).rules} {U : RuleFamilyTransport P}
  (H : RuleAdmissibility U (fun a => nativePredicates (i a) (J a) (extra a) (O a) (auxAllowed a)))
  (A : RawRuleRecordTransport (fun a => (O a).rules))
  (objects : ∀ {a b : B} (f : a ⟶ b) x, (A.map f).obj x = (U.raw f).onData none x)

/-- On every fiber of the same admissible rule family, forget the original decorated
record to the actual total-model change obtained from its independent primitive tests. -/
abbrev nativeReadout (a : B) :
    (H.semanticFamily A objects).obj ⟨a⟩ ⥤ ChangeGroupoid TotalModel.{u} :=
  realChangeFunctorNative (i a) (J a) (extra a)

variable (L : EndpointTransport (H.semanticFamily A objects) (setModelFamily B)
    (leftEndpoint (H.semanticFamily A objects) (setModelFamily B) (nativeReadout H A objects)))
  (K : EndpointTransport (H.semanticFamily A objects) (setModelFamily B)
    (rightEndpoint (H.semanticFamily A objects) (setModelFamily B) (nativeReadout H A objects)))
  (square : StateSquare (H.semanticFamily A objects) (setModelFamily B) (nativeReadout H A objects) L K)

include L K square in
/-- Definition 8.1 supplies the source family of the actual forgetful comparison in
Construction 8.8. Its action on arrows uses the original decorated commuting square. -/
def nativeChangeComparison :
    FamilyComparison (H.semanticFamily A objects) (changeFamily (setModelFamily B)) :=
  changeComparison (H.semanticFamily A objects) (setModelFamily B) (nativeReadout H A objects) L K square

/-- Projection of the comparison to the actual carrier functions is pointwise
the original state entry, for every independently admissible record. -/
theorem nativeChangeComparison_state (a : B) (x : (H.semanticFamily A objects).obj ⟨a⟩)
    (s : (S a).signature.SortType) (t : ((left (J a)).obj x.obj).carrier s) :
    (((nativeChangeComparison H A objects L K square).app a).obj x).of.hom.fiber.hom.onSort s t =
      state (J a) x.obj s t := rfl

/-- The generated evaluation composes with the forgetful comparison built from
the primitive records of precisely the same admissible rules. -/
def generatedChanges (W : RuleComparisonWords U) (meaning : RuleWordMeanings W (A.restrict H objects))
    (sound : ∀ a, LocallySound (O a).rules
      (nativePredicates (i a) (J a) (extra a) (O a) (auxAllowed a)))
    (relations : ∀ a, RelationsSound (P a)) :
    FamilyComparison (generatedSyntaxRuleFamily W) (changeFamily (setModelFamily B)) :=
  (H.evaluationPseudonatural W A objects meaning sound relations).comp
    (nativeChangeComparison H A objects L K square)

end NativeFamily

section VariableTranslations

open SHIGURE.SemanticChanges

variable {B : Type b} [Category.{h} B] {S T : Theory.{u}}
  {J : B → VariableNativeRecords.Decorations.{u,j,hj} S T}
  {data : B → G.Aux → Type (max (u + 1) j)}
  {O : ∀ a, Operations G (VariableNativeRecords.Raw (J a)) (data a)}

/-- The output inclusion tests the actual words selected by each individual raw record. -/
abbrev variablePredicates (extra : ∀ a, VariableNativeRecords.Raw (J a) → Prop)
    (auxAllowed : ∀ a t, Set (data a t)) (a : B) : AdmissibleData (O a).rules :=
  (O a).predicates (VariableNativeRecords.Q (J a) (extra a)) (auxAllowed a)

variable {P : ∀ a : B, RulePresentation (O a).rules} {U : RuleFamilyTransport P}
  {extra : ∀ a, VariableNativeRecords.Raw (J a) → Prop} {auxAllowed : ∀ a t, Set (data a t)}

/-- Invariance of all written Laws and primitive tests follows from the original
comparisons. Only the additional predicate and the given all-types transport need hypotheses. -/
def variableRuleAdmissibility
    (keep : ∀ a {x y : VariableNativeRecords.Raw (J a)}, (x ⟶ y) → extra a x → extra a y)
    (transport : ∀ {a b : B} (f : a ⟶ b), (U.raw f).PreservesAdmissible
      (variablePredicates (O := O) extra auxAllowed a) (variablePredicates (O := O) extra auxAllowed b)) :
    RuleAdmissibility U (variablePredicates (O := O) extra auxAllowed) where
  invariant a := by
    intro x y g
    exact VariableNativeRecords.q_iff_of_comparison (J a) (extra a) (keep a) g
  transport := transport

variable (H : RuleAdmissibility U (variablePredicates (O := O) extra auxAllowed))
  (A : RawRuleRecordTransport (fun a => (O a).rules))
  (objects : ∀ {a b : B} (f : a ⟶ b) x, (A.map f).obj x = (U.raw f).onData none x)

/-- Commuting squares of the untested endpoint structures implement transport of the
original tagged carriers. The words may change representatives. The equations are
on the given raw action and do not depend on an admissibility proof. -/
structure BaseTransport where
  /-- Compare the transported primitive diagram with the original diagram. -/
  comparison {a b : B} (f : a ⟶ b) (x : VariableNativeRecords.Raw (J a)) :
    ((A.map f).obj x).of.base ⟶ x.of.base
  /-- Transport respects both endpoint components of every raw comparison. -/
  naturality {a b : B} (f : a ⟶ b) {x y : VariableNativeRecords.Raw (J a)} (t : x ⟶ y) :
    ((A.map f).map t).iso.hom.base ≫ comparison f y = comparison f x ≫ t.iso.hom.base
  /-- Identity transport uses the primitive component of the specified unit. -/
  unit (a : B) (x : VariableNativeRecords.Raw (J a)) :
    comparison (𝟙 a) x = ((A.unit a).hom.app x).iso.hom.base
  /-- Successive transports paste the primitive components of the specified composite. -/
  composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : VariableNativeRecords.Raw (J a)) :
    comparison (f ≫ g) x = ((A.comp f g).hom.app x).iso.hom.base ≫
      comparison g ((A.map f).obj x) ≫ comparison f x

/-- The undecorated primitive diagram of a raw record, with its genuine comparison maps. -/
private def baseProjection (a : B) :
    VariableNativeRecords.Raw (J a) ⥤ VariableNativeRecords.Base S T :=
  Core.inclusion _ ⋙ Pseudofunctor.CoGrothendieck.forget (J a)

/-- Read the source structure from an untested diagram and the source map of a raw square. -/
private def baseSource (S T : Theory.{u}) : VariableNativeRecords.Base S T ⥤ Structure S.signature where
  obj x := x.of.change.X
  map t := t.iso.hom.hom.2.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Read the target structure from an untested diagram and the target map of a raw square. -/
private def baseTarget (S T : Theory.{u}) : VariableNativeRecords.Base S T ⥤ Structure T.signature where
  obj x := x.of.change.Y
  map t := t.iso.hom.hom.2.right
  map_id _ := rfl
  map_comp _ _ := rfl

variable {V : Theory.{u}} (E₀ : VariableNativeRecords.Base S T ⥤ Structure V.signature)
  (law : ∀ a (x : VariableNativeRecords.Adm (J a) (extra a)), V.Holds (E₀.obj x.obj.of.base))

/-- Realize one of the admitted endpoints using just the corresponding independent Law proof. -/
private abbrev admittedEndpoint (a : B) : VariableNativeRecords.Adm (J a) (extra a) ⥤ TotalModel.{u} :=
  V.modelProperty.lift ((VariableNativeRecords.Q (J a) (extra a)).ι ⋙
    baseProjection (J := J) a ⋙ E₀) (law a) ⋙ fiberInclusion V

variable (β : BaseTransport A)

/-- Map a raw arrow between objects satisfying the displayed property. -/
private abbrev mappedEndpoint {C D M : Type*} [Category* C] [Category* D] [Category* M]
    (F : C ⥤ D) (P₀ : ObjectProperty D) (K₀ : P₀.FullSubcategory ⥤ M)
    {x y : C} (f : x ⟶ y) (hx : P₀ (F.obj x)) (hy : P₀ (F.obj y)) :
    K₀.obj ⟨F.obj x, hx⟩ ⟶ K₀.obj ⟨F.obj y, hy⟩ :=
  K₀.map (ObjectProperty.homMk (X := ⟨F.obj x, hx⟩) (Y := ⟨F.obj y, hy⟩) (F.map f))

/-- A prescribed pasting of untested endpoint arrows remains a pasting after
restriction to lawful endpoints and inclusion in the total model category. -/
private theorem mappedEndpointPasting {C D M : Type*} [Category* C] [Category* D] [Category* M]
    (F : C ⥤ D) (P₀ : ObjectProperty D) (K₀ : P₀.FullSubcategory ⥤ M)
    {x y z w : C} (m : x ⟶ w) (p : x ⟶ y) (q₀ : y ⟶ z) (r₀ : z ⟶ w)
    (eq : m = p ≫ q₀ ≫ r₀) (hx : P₀ (F.obj x)) (hy : P₀ (F.obj y))
    (hz : P₀ (F.obj z)) (hw : P₀ (F.obj w)) :
    mappedEndpoint F P₀ K₀ m hx hw ≫ 𝟙 _ =
      mappedEndpoint F P₀ K₀ p hx hy ≫ mappedEndpoint F P₀ K₀ q₀ hy hz ≫
        mappedEndpoint F P₀ K₀ r₀ hz hw := by
  simp only [mappedEndpoint, Category.comp_id, ← Functor.map_comp]
  apply K₀.congr_map
  apply ObjectProperty.hom_ext
  change F.map m = F.map p ≫ F.map q₀ ≫ F.map r₀
  simp only [eq, Functor.map_comp]

/-- A fixed category with its identity coefficient action. -/
private abbrev constantCategory (B₀ : Type*) [Category* B₀] (C : Type*) [Category* C] :=
  ((Functor.const B₀).obj (Cat.of C)).toPseudoFunctor'

section Lift

variable {C₀ D₀ M₀ : Type*} [Category* C₀] [Category* D₀] [Category* M₀]
  (Z : Pseudofunctor (LocallyDiscrete B) Cat.{hq,q})
  (e : ∀ a : B, Z.obj ⟨a⟩ ⥤ C₀) (p₀ : C₀ ⥤ D₀) (Q₀ : ObjectProperty D₀)
  (k₀ : Q₀.FullSubcategory ⥤ M₀) (keep : ∀ a x, Q₀ (p₀.obj ((e a).obj x)))
  (z₀ : EndpointTransport Z (constantCategory B C₀) e)

/-- Lift the endpoint of an abstract record family along its independent property. -/
private abbrev liftedReadout (a : B) : Z.obj ⟨a⟩ ⥤ M₀ :=
  Q₀.lift (e a ⋙ p₀) (keep a) ⋙ k₀

/-- Lift endpoint transports before choosing a model category or a record presentation. -/
private def mapEndpointTransport :
    EndpointTransport Z (constantCategory B M₀) (liftedReadout Z e p₀ Q₀ k₀ keep) where
  iso f x := k₀.mapIso (ObjectProperty.isoMk Q₀ (p₀.mapIso (z₀.iso f x)))
  naturality f := by
    intro x y t
    change k₀.map _ ≫ k₀.map _ = k₀.map _ ≫ k₀.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply k₀.congr_map
    apply ObjectProperty.hom_ext
    simpa only [Functor.map_comp] using p₀.congr_map (z₀.naturality f t)
  unit a x := by
    change k₀.map _ ≫ 𝟙 _ = k₀.map _
    rw [Category.comp_id]
    apply k₀.congr_map
    apply ObjectProperty.hom_ext
    have w := z₀.unit a x
    change (z₀.iso (𝟙 a) x).hom ≫ 𝟙 _ = _ at w
    rw [Category.comp_id] at w
    exact p₀.congr_map w
  composition f g x := by
    have w := z₀.composition f g x
    change (z₀.iso (f ≫ g) x).hom ≫ 𝟙 _ = _ at w
    rw [Category.comp_id] at w
    exact mappedEndpointPasting p₀ Q₀ k₀ _ _ _ _ w
      (keep _ ((Z.map (f ≫ g).toLoc).toFunctor.obj x))
      (keep _ ((Z.map g.toLoc).toFunctor.obj ((Z.map f.toLoc).toFunctor.obj x)))
      (keep _ ((Z.map f.toLoc).toFunctor.obj x)) (keep _ x)

end Lift

/-- Read the underlying primitive diagram of an independently admitted record. -/
private abbrev admittedBase (a : B) :=
  (VariableNativeRecords.Q (J a) (extra a)).ι ⋙ baseProjection (J := J) a

include β in
/-- The primitive record action induces endpoint transport into the constant
category of tagged diagrams, before any model-level construction. -/
private def primitiveTransport :
    EndpointTransport (H.semanticFamily A objects) (constantCategory B (VariableNativeRecords.Base S T))
      (admittedBase (J := J) (extra := extra)) where
  iso f x := asIso (β.comparison f x.obj)
  naturality f := by intro x y t; exact β.naturality f t.hom
  unit a x := by
    change β.comparison (𝟙 a) x.obj ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact β.unit a x.obj
  composition f g x := by
    change β.comparison (f ≫ g) x.obj ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact β.composition f g x.obj

include β in
/-- The native endpoint comparison is the functorial model lift of the original
raw action on tagged diagrams. -/
private def liftEndpoint :
    EndpointTransport (H.semanticFamily A objects) (setModelFamily B) (admittedEndpoint E₀ law) :=
  mapEndpointTransport (H.semanticFamily A objects) (admittedBase (J := J) (extra := extra))
    E₀ V.modelProperty (fiberInclusion V) law (primitiveTransport H A objects β)

/-- On the exact admissible output fiber, each record supplies its own interpretation
and its own actual preserving map, including comparisons between different words. -/
abbrev variableReadout (a : B) :
    (H.semanticFamily A objects).obj ⟨a⟩ ⥤ ChangeGroupoid TotalModel.{u} :=
  VariableNativeRecords.realChangeFunctor (J a) (extra a)

include β in
/-- Source transport is the lifted source component of the original primitive square. -/
abbrev variableSourceTransport :
    EndpointTransport (H.semanticFamily A objects) (setModelFamily B)
      (leftEndpoint (H.semanticFamily A objects) (setModelFamily B) (variableReadout H A objects)) :=
  liftEndpoint H A objects (baseSource S T) (fun _ x => x.property.1) β

include β in
/-- Target transport is the lifted target component of the same primitive square. -/
abbrev variableTargetTransport :
    EndpointTransport (H.semanticFamily A objects) (setModelFamily B)
      (rightEndpoint (H.semanticFamily A objects) (setModelFamily B) (variableReadout H A objects)) :=
  liftEndpoint H A objects (baseTarget S T) (fun _ x => x.property.2.1) β

/-- A primitive square between records with different decorations gives a square of total
model arrows. The source and target model maps are the original structure components. -/
private theorem crossBaseSquare {J₁ J₂ : VariableNativeRecords.Decorations.{u,j,hj} S T}
    {q₁ : VariableNativeRecords.Raw J₁ → Prop} {q₂ : VariableNativeRecords.Raw J₂ → Prop}
    (x : VariableNativeRecords.Adm J₁ q₁) (y : VariableNativeRecords.Adm J₂ q₂)
    (t : x.obj.of.base ⟶ y.obj.of.base) :
    (fiberInclusion S).map (ObjectProperty.homMk (X := (VariableNativeRecords.sourceModel J₁ q₁).obj x)
      (Y := (VariableNativeRecords.sourceModel J₂ q₂).obj y) t.iso.hom.hom.2.left) ≫
        VariableNativeRecords.totalState J₂ q₂ y =
      VariableNativeRecords.totalState J₁ q₁ x ≫
        (fiberInclusion T).map (ObjectProperty.homMk (X := (VariableNativeRecords.targetModel J₁ q₁).obj x)
          (Y := (VariableNativeRecords.targetModel J₂ q₂).obj y) t.iso.hom.hom.2.right) := by
  refine VariableNativeRecords.vertical_of_tagged
    (q := Theory.ofInterpretation (VariableNativeRecords.original J₁ x.obj).interpretation)
    (q' := Theory.ofInterpretation (VariableNativeRecords.original J₂ y.obj).interpretation)
    (X := (VariableNativeRecords.sourceModel J₁ q₁).obj x) (X' := (VariableNativeRecords.sourceModel J₂ q₂).obj y)
    (Y := (VariableNativeRecords.targetModel J₁ q₁).obj x) (Y' := (VariableNativeRecords.targetModel J₂ q₂).obj y)
    (Discrete.eq_of_hom t.iso.hom.hom.1) (ObjectProperty.homMk t.iso.hom.hom.2.left)
    (ObjectProperty.homMk t.iso.hom.hom.2.right) (VariableNativeRecords.totalState J₁ q₁ x).fiber
    (VariableNativeRecords.totalState J₂ q₂ y).fiber ?_
  intro s z
  exact ConcreteCategory.congr_hom t.iso.hom.hom.2.w ⟨s, z⟩

include β in
/-- The comparison of the translated words and the raw tagged state square imply
commutativity of the extracted state arrows. Both come from the same untested diagram. -/
theorem variableStateSquare :
    StateSquare (H.semanticFamily A objects) (setModelFamily B) (variableReadout H A objects)
      (variableSourceTransport H A objects β) (variableTargetTransport H A objects β) := by
  intro a b f x
  let y : VariableNativeRecords.Adm (J b) (extra b) :=
    ((H.semanticFamily A objects).map f.toLoc).toFunctor.obj x
  exact crossBaseSquare (J₁ := J b) (J₂ := J a) (q₁ := extra b) (q₂ := extra a)
    y x (β.comparison f x.obj)

include β in
/-- The forgetful comparison on variable-word records is determined by the original
rule action and untested primitive diagrams over the coefficient or context base. -/
def variableChangeComparison :
    FamilyComparison (H.semanticFamily A objects) (changeFamily (setModelFamily B)) :=
  changeComparison (H.semanticFamily A objects) (setModelFamily B) (variableReadout H A objects)
    (variableSourceTransport H A objects β) (variableTargetTransport H A objects β)
    (variableStateSquare H A objects β)

/-- Projection to the theory category recovers the chosen interpretation of this record. -/
theorem variableChangeComparison_base (a : B) (x : (H.semanticFamily A objects).obj ⟨a⟩) :
    (((variableChangeComparison H A objects β).app a).obj x).of.hom.base =
      Theory.ofInterpretation (VariableNativeRecords.original (J a) x.obj).interpretation := rfl

/-- Projection of the state arrow recovers the original function at every source sort. -/
theorem variableChangeComparison_onSort (a : B) (x : (H.semanticFamily A objects).obj ⟨a⟩)
    (s : S.signature.SortType) (z : ((VariableNativeRecords.left (J a)).obj x.obj).carrier s) :
    (((variableChangeComparison H A objects β).app a).obj x).of.hom.fiber.hom.onSort s z =
      (VariableNativeRecords.original (J a) x.obj).change.f s z := rfl

include β in
/-- Evaluate the quotient syntax in its own admissible family and then forget the
actual variable-word records through the primitive coefficient comparisons. -/
def variableGeneratedChanges (W : RuleComparisonWords U) (meaning : RuleWordMeanings W (A.restrict H objects))
    (sound : ∀ a, LocallySound (O a).rules (variablePredicates (O := O) extra auxAllowed a))
    (relations : ∀ a, RelationsSound (P a)) :
    FamilyComparison (generatedSyntaxRuleFamily W) (changeFamily (setModelFamily B)) :=
  (H.evaluationPseudonatural W A objects meaning sound relations).comp (variableChangeComparison H A objects β)

/-- On every generated candidate the actual semantic state is the original function of
the evaluated record, with the translation and witnesses chosen in that very record. -/
theorem variableGeneratedChanges_onSort (W : RuleComparisonWords U)
    (meaning : RuleWordMeanings W (A.restrict H objects))
    (sound : ∀ a, LocallySound (O a).rules (variablePredicates (O := O) extra auxAllowed a))
    (relations : ∀ a, RelationsSound (P a)) (a : B) (x : SyntaxGroupoid (P a))
    (s : S.signature.SortType) (z : ((VariableNativeRecords.left (J a)).obj x.as.as.candidate.eval).carrier s) :
    (((variableGeneratedChanges H A objects β W meaning sound relations).app a).obj x).of.hom.fiber.hom.onSort s z =
      (VariableNativeRecords.original (J a) x.as.as.candidate.eval).change.f s z := rfl

/-- Quotient evaluation maps every word to an actual comparison of the transported
fixed data and witnesses of the two independently admitted variable-word records. -/
def variableEvaluationWitness (a : B)
    (sound : LocallySound (O a).rules (variablePredicates (O := O) extra auxAllowed a))
    (relations : RelationsSound (P a)) {x y : SyntaxGroupoid (P a)} (g : x ⟶ y) :=
  VariableNativeRecords.witnessComparison (J a)
    ((evaluationFunctor (P a) (variablePredicates (O := O) extra auxAllowed a) sound relations).map g).hom

/-- Constant raw transport for the set-based coefficient semantics. The auxiliary
types and the rules may still vary over the coefficient category. -/
def constantRawRecords (J₀ : VariableNativeRecords.Decorations.{u,j,hj} S T)
    (operations : ∀ a : B, Operations G (VariableNativeRecords.Raw J₀) (data a)) :
    RawRuleRecordTransport (fun a => (operations a).rules) where
  map _ := 𝟭 _
  unit _ := Iso.refl _
  comp _ _ := Iso.refl _
  left_triangle _ x := by change 𝟙 x ≫ 𝟙 x = 𝟙 x; exact Category.id_comp _
  right_triangle _ x := by change 𝟙 x ≫ 𝟙 x = 𝟙 x; exact Category.id_comp _
  pentagon _ _ _ x := by change 𝟙 x ≫ 𝟙 x = 𝟙 x ≫ 𝟙 x ≫ 𝟙 x; simp

/-- The canonical raw square for set-based coefficient transport is the identity
of the primitive diagram, including its original translation and state function. -/
def constantBaseTransport (J₀ : VariableNativeRecords.Decorations.{u,j,hj} S T)
    (operations : ∀ a : B, Operations G (VariableNativeRecords.Raw J₀) (data a)) :
    BaseTransport (J := fun _ => J₀) (O := operations) (constantRawRecords J₀ operations) where
  comparison _ x := 𝟙 x.of.base
  naturality _ := by
    intro x y t
    change t.iso.hom.base ≫ 𝟙 _ = 𝟙 _ ≫ t.iso.hom.base
    simp
  unit _ _ := rfl
  composition _ _ x := by change 𝟙 x.of.base = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _; simp

end VariableTranslations

end SHIGURE.ConstrainedChanges.PrimitiveOutputRules
