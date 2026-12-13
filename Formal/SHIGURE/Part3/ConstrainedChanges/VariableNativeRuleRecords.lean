import Formal.SHIGURE.Part3.ConstrainedChanges.NativeAdmissibleRuleFamily
import Mathlib.CategoryTheory.Products.Basic

/-!
# Native records with independently chosen translations

For two specified endpoint theories each record chooses its own interpretation.
A comparison over identity theory maps consists of a commuting square of raw
structure isomorphisms and equality of the represented theory arrows. The
square uses the disjoint union of the sorted carriers, so it is defined even
on a structure failing its written Laws. Fixed data and witnesses are choices
over these squares, with their own transported comparisons.
-/

open CategoryTheory
open SHIGURE.SemanticChanges

universe u j hj

namespace SHIGURE.ConstrainedChanges.VariableNativeRecords

/-- Disjoint union of all sorted carriers, retaining the sort of each element. -/
def taggedCarrier (σ : Signature.{u}) : Structure σ ⥤ Type u where
  obj X := Σ s, X.carrier s
  map f := asHom fun a => ⟨a.1, f.onSort a.1 a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each output chooses the words interpreting the source primitives. -/
structure Entry (S T : Theory.{u}) where
  /-- The chosen interpretation before its class in the theory category is taken. -/
  interpretation : Interpretation S T
  /-- Raw primitive structures and a family of functions at the translated sorts. -/
  change : RawNativeChange interpretation

variable {S T : Theory.{u}}

/-- Carrier diagram for Definition 8.1. Tagging each state with its translated sort places records
with different interpretations in the same comma category. -/
def diagram (e : Entry S T) : Comma (taggedCarrier S.signature) (taggedCarrier T.signature) :=
  ⟨e.change.X, e.change.Y, asHom fun a => ⟨e.interpretation.onSort a.1, e.change.f a.1 a.2⟩⟩

/-- Vertical comparisons keep the theory arrow and compare the primitive carrier diagram. -/
def presentation (e : Entry S T) :
    Discrete (S ⟶ T) × Comma (taggedCarrier S.signature) (taggedCarrier T.signature) :=
  (⟨Theory.ofInterpretation e.interpretation⟩, diagram e)

/-- All raw entries, equipped with all invertible vertical squares of their presentations. -/
abbrev Base (S T : Theory.{u}) := Core (InducedCategory _ (@presentation S T))

/-- The actual primitive data, including the written representative. -/
def entry (x : Base S T) : Entry S T := x.of

/-- Construct a comparison from equivalent translations and a commuting endpoint square. -/
def compare {x y : Base S T}
    (h : (entry x).interpretation.Equivalent (entry y).interpretation)
    (l : (entry x).change.X ≅ (entry y).change.X) (r : (entry x).change.Y ≅ (entry y).change.Y)
    (square : (taggedCarrier _).map l.hom ≫ (diagram (entry y)).hom =
      (diagram (entry x)).hom ≫ (taggedCarrier _).map r.hom) : x ⟶ y :=
  ⟨InducedCategory.isoMk ((eqToIso (congrArg Discrete.mk ((Theory.ofInterpretation_eq_iff _ _).2 h))).prod
    (Comma.isoMk l r square))⟩

/-- Fixed data and witnesses vary over primitive comparisons, including between different words. -/
abbrev Decorations (S T : Theory.{u}) :=
  Pseudofunctor (LocallyDiscrete (Base S T)ᵒᵖ) Cat.{hj,j}

variable (J : Decorations S T)

/-- Decorated records and their invertible comparisons before any Law tests. -/
abbrev Raw := Core (Pseudofunctor.CoGrothendieck J)

/-- Retain a chosen witness at the given primitive record. -/
def record (e : Entry S T) (w : J.obj ⟨Opposite.op (⟨e⟩ : Base S T)⟩) : Raw J :=
  ⟨⟨⟨e⟩, w⟩⟩

/-- The original interpretation and primitive data of a decorated record. -/
def original (x : Raw J) : Entry S T := entry x.of.base

/-- The source structure of each record and the actual source maps of its comparisons. -/
def left : Raw J ⥤ Structure S.signature where
  obj x := (original J x).change.X
  map g := g.iso.hom.base.iso.hom.hom.2.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The target structure of each record and the actual target maps of its comparisons. -/
def right : Raw J ⥤ Structure T.signature where
  obj x := (original J x).change.Y
  map g := g.iso.hom.base.iso.hom.hom.2.right
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The represented theory arrows of comparable records coincide even when their words differ. -/
theorem class_eq {x y : Raw J} (g : x ⟶ y) :
    Theory.ofInterpretation (original J x).interpretation = Theory.ofInterpretation (original J y).interpretation :=
  Discrete.eq_of_hom g.iso.hom.base.iso.hom.hom.1

/-- The comparison of witnesses over the primitive square retains its original source and target. -/
def witnessComparison {x y : Raw J} (g : x ⟶ y) :
    x.of.fiber ⟶ (J.map g.iso.hom.base.op.toLoc).toFunctor.obj y.of.fiber :=
  g.iso.hom.fiber

/-- The underlying endpoint square commutes on each tagged element before either endpoint is lawful. -/
theorem point_square {x y : Raw J} (g : x ⟶ y) (s : S.signature.SortType)
    (a : ((left J).obj x).carrier s) :
    (Sigma.mk ((original J y).interpretation.onSort s)
      ((original J y).change.f s (((left J).map g).onSort s a)) : Σ t, ((right J).obj y).carrier t) =
    Sigma.mk ((original J x).interpretation.onSort s)
      (((right J).map g).onSort _ ((original J x).change.f s a)) := by
  exact ConcreteCategory.congr_hom g.iso.hom.base.iso.hom.hom.2.w ⟨s, a⟩

variable (extra : Raw J → Prop)

/-- Both written Law families, the chosen words' primitive tests, and the chosen extra condition. -/
def Q : ObjectProperty (Raw J) := fun x => (original J x).change.admissible (extra x)

/-- Independent tests on a raw record with its own chosen interpretation. -/
theorem mem_iff (x : Raw J) : Q J extra x ↔ S.Holds ((left J).obj x) ∧ T.Holds ((right J).obj x) ∧
    (original J x).change.rawPrimitivePreserves ∧ extra x := Iff.rfl

/-- Independently admitted records retain every comparison of their underlying decorated records. -/
abbrev Adm := (Q J extra).FullSubcategory

/-- The source of an admitted record is the model obtained from its own written Law test. -/
def sourceModel : Adm J extra ⥤ Model S :=
  S.modelProperty.lift ((Q J extra).ι ⋙ left J) (fun x => x.property.1)

/-- The target of an admitted record is the model obtained from its own written Law test. -/
def targetModel : Adm J extra ⥤ Model T :=
  T.modelProperty.lift ((Q J extra).ι ⋙ right J) (fun x => x.property.2.1)

/-- Primitive tests on the recorded words produce a semantic arrow on the original functions. -/
noncomputable def totalState (x : Adm J extra) :
    TotalModel.ofModel S ((sourceModel J extra).obj x) ⟶ TotalModel.ofModel T ((targetModel J extra).obj x) :=
  (original J x.obj).change.actualChange x.property.1 x.property.2.1 x.property.2.2.1

/-- The admitted arrow retains the class of this record's translation. -/
theorem totalState_base (x : Adm J extra) :
    (totalState J extra x).base = Theory.ofInterpretation (original J x.obj).interpretation := rfl

/-- Every component of the admitted arrow reads the original function. -/
theorem totalState_onSort (x : Adm J extra) (s : S.signature.SortType) (a : ((left J).obj x.obj).carrier s) :
    (totalState J extra x).fiber.hom.onSort s a = (original J x.obj).change.f s a := rfl


/-- Every representative of a quotient theory arrow has this map of sorts. -/
def quotientSort (q : S ⟶ T) : S.signature.SortType → T.signature.SortType :=
  Quotient.liftOn q (fun i : Interpretation S T => i.onSort)
    (fun _ _ h => Interpretation.Equivalent.onSort_eq h)

/-- Recover the target carrier at the quotient arrow's translated sort after its target Law check. -/
private theorem pullbackCarrier (q : S ⟶ T) (Y : Model T) (s : S.signature.SortType) :
    ((Theory.modelPullback q).obj Y).obj.carrier s = Y.obj.carrier (quotientSort q s) := by
  induction q using Quotient.inductionOn with
  | _ i => rfl

/-- A value in a semantic pullback, tagged with its sort in the original target. -/
noncomputable def taggedValue (q : S ⟶ T) (Y : Model T) (s : S.signature.SortType)
    (v : ((Theory.modelPullback q).obj Y).obj.carrier s) : Σ t, Y.obj.carrier t :=
  ⟨quotientSort q s, cast (pullbackCarrier q Y s) v⟩

/-- The original target and sort tag distinguish every value of a fixed pullback carrier. -/
private theorem tagged_injective (q : S ⟶ T) (Y : Model T) (s : S.signature.SortType) :
    Function.Injective (taggedValue q Y s) := by
  intro a b same
  exact (cast_bijective (pullbackCarrier q Y s)).injective
    (@sigma_mk_injective _ Y.obj.carrier (quotientSort q s) _ _ same)

/-- Pulling back a target model map leaves its action on tagged target values unchanged. -/
private theorem tagged_map (q : S ⟶ T) {Y Z : Model T} (r : Y ⟶ Z) (s : S.signature.SortType)
    (a : ((Theory.modelPullback q).obj Y).obj.carrier s) :
    taggedValue q Z s (((Theory.modelPullback q).map r).hom.onSort s a) =
      (taggedCarrier _).map r.hom (taggedValue q Y s a) := by
  induction q using Quotient.inductionOn with
  | _ i => rfl

/-- Equal represented theory arrows and a commuting tagged square give a square in the total
category. The equality of theory arrows alone does not identify the state maps. -/
theorem vertical_of_tagged {q q' : S ⟶ T} (same : q = q')
    {X X' : Model S} {Y Y' : Model T} (l : X ⟶ X') (r : Y ⟶ Y')
    (f : X ⟶ (Theory.modelPullback q).obj Y) (f' : X' ⟶ (Theory.modelPullback q').obj Y')
    (square : ∀ s a, taggedValue q' Y' s (f'.hom.onSort s (l.hom.onSort s a)) =
      (taggedCarrier _).map r.hom (taggedValue q Y s (f.hom.onSort s a))) :
    (NativeRuleRecords.fiberInclusion S).map l ≫
      (TotalModel.homMk q' f' : TotalModel.ofModel S X' ⟶ TotalModel.ofModel T Y') =
      (TotalModel.homMk q f : TotalModel.ofModel S X ⟶ TotalModel.ofModel T Y) ≫
        (NativeRuleRecords.fiberInclusion T).map r := by
  subst q'
  apply NativeRuleRecords.vertical_square Theory.modelSemantics.toPseudoFunctor' q l r f f'
  apply Model.hom_ext
  intro s a
  apply tagged_injective q Y' s
  rw [Model.comp_apply, Model.comp_apply]
  exact (square s a).trans (tagged_map q r s (f.hom.onSort s a)).symm

/-- The actual total state commutes with the two original endpoint comparisons. -/
theorem totalState_square {x y : Adm J extra} (g : x ⟶ y) :
    (NativeRuleRecords.fiberInclusion S).map ((sourceModel J extra).map g) ≫ totalState J extra y =
      totalState J extra x ≫ (NativeRuleRecords.fiberInclusion T).map ((targetModel J extra).map g) :=
  vertical_of_tagged (class_eq J g.hom) ((sourceModel J extra).map g) ((targetModel J extra).map g)
    (totalState J extra x).fiber (totalState J extra y).fiber (point_square J g.hom)

/-- The commuting squares of any natural transformation form an arrow-valued functor. -/
private def arrowsOfTransformation {C D : Type*} [Category* C] [Category* D]
    {L R : C ⥤ D} (η : L ⟶ R) : C ⥤ Arrow D where
  obj x := Arrow.mk (η.app x)
  map g := Arrow.homMk (L.map g) (R.map g) (η.naturality g)
  map_id x := by apply Arrow.hom_ext <;> simp
  map_comp f g := by apply Arrow.hom_ext <;> simp

/-- All original endpoint maps commute with the states in their actual total model category. -/
noncomputable def totalStates : sourceModel J extra ⋙ NativeRuleRecords.fiberInclusion S ⟶
    targetModel J extra ⋙ NativeRuleRecords.fiberInclusion T where
  app := totalState J extra
  naturality _ _ g := totalState_square J extra g

/-- The natural square on every primitive record comparison is an arrow-category morphism. -/
noncomputable def totalArrows : Adm J extra ⥤ Arrow TotalModel :=
  arrowsOfTransformation (totalStates J extra)

/-- Forget the retained witnesses and keep the native change and its invertible endpoint square. -/
noncomputable def realChangeFunctor : Adm J extra ⥤ ChangeGroupoid TotalModel where
  obj x := ⟨(totalArrows J extra).obj x⟩
  map g := by
    letI : IsIso ((Q J extra).ι.map g) := inferInstanceAs (IsIso g.hom)
    letI : IsIso g := isIso_of_reflects_iso g (Q J extra).ι
    exact ⟨(totalArrows J extra).mapIso (asIso g)⟩
  map_id x := by
    apply Core.hom_ext
    exact (totalArrows J extra).map_id x
  map_comp f g := by
    apply Core.hom_ext
    exact (totalArrows J extra).map_comp f g

/-- The actual change comparison uses the source map of its original primitive square. -/
theorem realChangeFunctor_map_left {x y : Adm J extra} (g : x ⟶ y) :
    ((realChangeFunctor J extra).map g).iso.hom.left =
    (NativeRuleRecords.fiberInclusion S).map ((sourceModel J extra).map g) := rfl

/-- The actual change comparison uses the target map of its original primitive square. -/
theorem realChangeFunctor_map_right {x y : Adm J extra} (g : x ⟶ y) :
    ((realChangeFunctor J extra).map g).iso.hom.right =
    (NativeRuleRecords.fiberInclusion T).map ((targetModel J extra).map g) := rfl


/-- Conjugating a preserving model map by endpoint isomorphisms computes the unique map
of tagged carriers on the other side of a commuting square. -/
private theorem transfer_model_map {q q' : S ⟶ T} (same : q = q')
    {X X' : Model S} {Y Y' : Model T} (l : X ≅ X') (r : Y ≅ Y')
    (f : X ⟶ (Theory.modelPullback q).obj Y)
    (target : ∀ s, X'.obj.carrier s → Σ t, Y'.obj.carrier t)
    (square : ∀ s a, target s (l.hom.hom.onSort s a) =
      (taggedCarrier _).map r.hom.hom (taggedValue q Y s (f.hom.onSort s a))) :
    ∃ g : X' ⟶ (Theory.modelPullback q').obj Y',
      ∀ s a, taggedValue q' Y' s (g.hom.onSort s a) = target s a := by
  subst q'
  refine ⟨l.inv ≫ f ≫ (Theory.modelPullback q).map r.hom, ?_⟩
  intro s a
  simp only [Model.comp_apply, tagged_map]
  have h := square s (l.inv.hom.onSort s a)
  have e : l.hom.hom.onSort s (l.inv.hom.onSort s a) = a :=
    congrArg (fun k : X' ⟶ X' => k.hom.onSort s a) l.inv_hom_id
  rw [e] at h
  exact h.symm

/-- Each primitive comparison transports the written Laws and the preserving map.
The additional predicate is transported by its specified comparison action. -/
theorem q_map (keep : ∀ {x y : Raw J}, (x ⟶ y) → extra x → extra y)
    {x y : Raw J} (g : x ⟶ y) (hx : Q J extra x) : Q J extra y := by
  let le := (left J).mapIso (asIso g)
  let re := (right J).mapIso (asIso g)
  have hs : S.Holds ((left J).obj y) := fun n => Structure.law_holds_of_iso le (hx.1 n)
  have ht : T.Holds ((right J).obj y) := fun n => Structure.law_holds_of_iso re (hx.2.1 n)
  let l : (⟨(left J).obj x, hx.1⟩ : Model S) ≅ ⟨(left J).obj y, hs⟩ :=
    ObjectProperty.isoMk S.modelProperty le
  let r : (⟨(right J).obj x, hx.2.1⟩ : Model T) ≅ ⟨(right J).obj y, ht⟩ :=
    ObjectProperty.isoMk T.modelProperty re
  obtain ⟨k, hk⟩ := transfer_model_map (class_eq J g) l r
    ((original J x).change.actualModelHom hx.1 hx.2.1 hx.2.2.1)
    (fun s a => ⟨(original J y).interpretation.onSort s, (original J y).change.f s a⟩)
    (point_square J g)
  refine ⟨hs, ht, (original J y).change.preserves_of_hom hs ht k ?_, keep g hx.2.2.2⟩
  intro s a
  exact @sigma_mk_injective _ ((right J).obj y).carrier ((original J y).interpretation.onSort s) _ _ (hk s a)

/-- Independent admissibility is invariant along every comparison of decorated raw records. -/
theorem q_iff_of_comparison (keep : ∀ {x y : Raw J}, (x ⟶ y) → extra x → extra y)
    {x y : Raw J} (g : x ⟶ y) : Q J extra x ↔ Q J extra y :=
  ⟨q_map J extra keep g, q_map J extra keep (inv g)⟩


end SHIGURE.ConstrainedChanges.VariableNativeRecords
