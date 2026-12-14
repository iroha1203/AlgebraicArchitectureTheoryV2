import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialSystems
import Formal.SHIGURE.Part3.QuotientsSymmetry.QuotientRepairs

/-! # Separated totalization of partial unary systems

Construction 9.19 identifies exact-domain morphisms with bottom-preserving maps
between total models. The resulting total system also provides the congruence
interval used in Theorem 9.20.

## Implementation notes

`SeparatedTotalization` takes the total operations and observations as primitive
data on the pointed state set. Its inverse construction uses `Part.ofOption`
on operation values and extracts an observation using separation at bottom.
Both constructions preserve the ordinary state carrier, including the empty
carrier. `Totalization` retains the presentation indexed by partial systems for
callers using `TotalHom` directly.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

namespace PartialUnarySystem

variable {E O : Type u}

/-- Construction 9.19 as a total unary system with a separated observation sort. -/
noncomputable def totalize (A : PartialUnarySystem E O) : UnarySystem E (Option O) where
  State := Option A.State
  operation := A.totalOperation
  observe := A.totalObserve

/-- The total-system word API agrees with the partial-system total-run API. -/
theorem totalize_word (A : PartialUnarySystem E O) (w : List E) (x : Option A.State) :
    A.totalize.word w x = A.totalRun w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact ih _

/-- Requirements on original states introduce no requested pair involving bottom. -/
def liftRequirement (A : PartialUnarySystem E O) (R : A.State → A.State → Prop)
    (x y : Option A.State) : Prop :=
  ∃ a b, x = some a ∧ y = some b ∧ R a b

/-- Lifted requirements on two original states are exactly the original relation. -/
theorem liftRequirement_some_iff (A : PartialUnarySystem E O)
    (R : A.State → A.State → Prop) (x y : A.State) :
    A.liftRequirement R (some x) (some y) ↔ R x y := by
  simp [liftRequirement]

/-- Theorem 9.20's interval, with its existing inclusion-order category. -/
abbrev PartialRepairInterval (A : PartialUnarySystem E O)
    (R : A.State → A.State → Prop) := RepairInterval A.totalize (A.liftRequirement R)

/-- A partial semantic arrow extends to an arrow of total unary systems. -/
def Hom.totalize {A B : PartialUnarySystem E O} (f : A ⟶ B) :
    A.totalize ⟶ B.totalize where
  toFun := f.totalMap
  operation_comm := f.totalMap_operation
  observe_comm := f.toTotalHom.observe_comm

/-- Construction 9.19's category of systems of the separated totalized form. -/
structure Totalization (E O : Type u) where
  /-- The original partial system specifies the permitted totalized object. -/
  source : PartialUnarySystem E O

/-- Bottom-preserving totalized arrows compose as actual functions. -/
instance : Category (Totalization E O) where
  Hom A B := TotalHom A.source B.source
  id A := (Hom.id A.source).toTotalHom
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_none := by simp only [Function.comp_apply, f.map_none, g.map_none]
      operation_comm := fun e x => by
        simp only [Function.comp_apply, f.operation_comm, g.operation_comm]
      observe_comm := fun x => (g.observe_comm _).trans (f.observe_comm x) }
  id_comp := by
    intros
    apply TotalHom.ext
    funext x
    cases x <;> rfl
  comp_id := by
    intro A B f
    apply TotalHom.ext
    funext x
    change Option.map _ (f.toFun x) = f.toFun x
    cases f.toFun x <;> rfl
  assoc := by intros; apply TotalHom.ext; rfl

/-- Construction 9.19 gives a genuine hom-set equivalence, including domain reflection. -/
noncomputable def totalHomEquiv (A B : PartialUnarySystem E O) :
    (A ⟶ B) ≃ TotalHom A B := Equiv.ofBijective _ (totalHom_bijective A B)

/-- Restriction of a totalized map recovers the exact-domain arrow. -/
noncomputable def TotalHom.restrict {A B : PartialUnarySystem E O} (f : TotalHom A B) :
    A ⟶ B := (totalHomEquiv A B).symm f

/-- Restriction recovers the original-state component of a totalized map. -/
theorem TotalHom.restrict_some {A B : PartialUnarySystem E O} (f : TotalHom A B)
    (x : A.State) : some (f.restrict.toFun x) = f.toFun (some x) := by
  exact congrArg (fun g : TotalHom A B => g.toFun (some x))
    ((totalHomEquiv A B).apply_symm_apply f)

/-- Construction 9.19 extends each map by fixing bottom, using domain preservation and reflection to
commute with total operations. -/
def totalizationFunctor : PartialUnarySystem E O ⥤ Totalization E O where
  obj A := ⟨A⟩
  map f := f.toTotalHom
  map_id _ := by
    apply TotalHom.ext
    funext x
    cases x <;> rfl
  map_comp _ _ := by
    apply TotalHom.ext
    funext x
    cases x <;> rfl

/-- In Construction 9.19 the hom equivalence gives the identity rule and cancellation of `some`
gives composition. -/
theorem restrict_functor_laws :
    (∀ A : Totalization E O, (𝟙 A : A ⟶ A).restrict = 𝟙 A.source) ∧
    (∀ {A B C : Totalization E O} (f : A ⟶ B) (g : B ⟶ C),
      (f ≫ g).restrict = f.restrict ≫ g.restrict) := by
  constructor
  · intro A
    exact (totalHomEquiv A.source A.source).symm_apply_apply _
  · intro A B C f g
    apply Hom.ext
    funext x
    apply Option.some.inj
    calc
      some ((f ≫ g).restrict.toFun x) = g.toFun (f.toFun (some x)) :=
        (f ≫ g).restrict_some x
      _ = g.toFun (some (f.restrict.toFun x)) := congrArg g.toFun (f.restrict_some x).symm
      _ = some (g.restrict.toFun (f.restrict.toFun x)) := (g.restrict_some _).symm

/-- In Construction 9.19 the separate bottom observation lets restriction recover maps between the
original partial systems. -/
noncomputable def restrictionFunctor : Totalization E O ⥤ PartialUnarySystem E O where
  obj A := A.source
  map f := f.restrict
  map_id := restrict_functor_laws.1
  map_comp := restrict_functor_laws.2

/-- The first functor composite is strictly the identity, as required for a category isomorphism. -/
theorem totalization_comp_restriction :
    (totalizationFunctor (E := E) (O := O)) ⋙ restrictionFunctor = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (totalHomEquiv A B).symm_apply_apply f

/-- The second functor composite is strictly the identity on the totalized category. -/
theorem restriction_comp_totalization :
    (restrictionFunctor (E := E) (O := O)) ⋙ totalizationFunctor = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (totalHomEquiv A.source B.source).apply_symm_apply f

/-- An independent total model of Construction 9.19, with the three laws of
the pointed extension on its operations and observations. -/
structure SeparatedTotalization (E O : Type u) where
  /-- The carrier of ordinary states in the pointed extension. -/
  State : Type u
  /-- A named total operation on ordinary states and bottom. -/
  operation : E → Option State → Option State
  /-- Observation in the pointed observation set. -/
  observe : Option State → Option O
  /-- Bottom is absorbing for every named operation. -/
  operation_none (e : E) : operation e none = none
  /-- Bottom receives the distinguished observation. -/
  observe_none : observe none = none
  /-- Ordinary states have an ordinary observation. -/
  observe_some (x : State) : (observe (some x)).isSome

namespace SeparatedTotalization

/-- The distinguished observation detects exactly the bottom state of Construction 9.19. -/
theorem observe_eq_none_iff (A : SeparatedTotalization E O) (x : Option A.State) :
    A.observe x = none ↔ x = none := by
  cases x with
  | none => simp only [A.observe_none]
  | some x => simp only [Option.ne_none_iff_isSome.mpr (A.observe_some x), Option.some_ne_none]

/-- A morphism of the total models in Construction 9.19 acts on the whole pointed set. -/
@[ext] structure Hom (A B : SeparatedTotalization E O) where
  /-- The map on pointed states. -/
  toFun : Option A.State → Option B.State
  /-- Bottom maps to bottom. -/
  map_none : toFun none = none
  /-- The total operations commute with the state map. -/
  operation_comm (e : E) (x : Option A.State) :
    toFun (A.operation e x) = B.operation e (toFun x)
  /-- The distinguished and ordinary observations are preserved. -/
  observe_comm (x : Option A.State) : B.observe (toFun x) = A.observe x

/-- Composition on the total side of Construction 9.19 is function composition. -/
instance : Category (SeparatedTotalization E O) where
  Hom := Hom
  id _ := ⟨id, rfl, fun _ _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by simp only [Function.comp_apply, f.map_none, g.map_none],
    fun e x => (congrArg g.toFun (f.operation_comm e x)).trans (g.operation_comm e _),
    fun x => (g.observe_comm _).trans (f.observe_comm x)⟩
  id_comp := by intros; apply Hom.ext; rfl
  comp_id := by intros; apply Hom.ext; rfl
  assoc := by intros; apply Hom.ext; rfl

/-- Restriction to ordinary states recovers a partial operation with its exact domain.
Observation extraction uses the separated observation at the given state. -/
def toPartial (A : SeparatedTotalization E O) : PartialUnarySystem E O where
  State := A.State
  operation e x := Part.ofOption (A.operation e (some x))
  observe x := (A.observe (some x)).get (A.observe_some x)

/-- A recovered operation is defined precisely when the total operation returns a state. -/
theorem toPartial_dom_iff (A : SeparatedTotalization E O) (e : E) (x : A.State) :
    (A.toPartial.operation e x).Dom ↔ (A.operation e (some x)).isSome :=
  Part.ofOption_dom _

/-- Construction 9.19: recovering a partial operation from a total option value preserves that value, including bottom. -/
private theorem toOption_ofOption (o : Option α) [d : Decidable (Part.ofOption o).Dom] :
    (Part.ofOption o).toOption = o := by
  have h : d = Part.ofOptionDecidable o := Subsingleton.elim _ _
  subst d
  exact Part.to_ofOption o

/-- Extending a recovered partial operation agrees with the original operation at every state. -/
theorem toPartial_totalOperation (A : SeparatedTotalization E O) (e : E) (x : Option A.State) :
    A.toPartial.totalOperation e x = A.operation e x := by
  cases x with
  | none => exact (A.operation_none e).symm
  | some x => exact @toOption_ofOption _ (A.operation e (some x)) (Classical.propDecidable _)

/-- The separated extension of recovered observations agrees pointwise on the whole pointed set. -/
theorem toPartial_totalObserve (A : SeparatedTotalization E O) (x : Option A.State) :
    A.toPartial.totalObserve x = A.observe x := by
  cases x with
  | none => exact A.observe_none.symm
  | some x => exact Option.some_get (A.observe_some x)

/-- Forget the separation laws to use the total-system word and congruence APIs of Chapter 9. -/
def toUnarySystem (A : SeparatedTotalization E O) : UnarySystem E (Option O) :=
  ⟨Option A.State, A.operation, A.observe⟩

/-- Executing a word in an independent total model evaluates its recovered partial run. -/
theorem word_eq_totalRun (A : SeparatedTotalization E O) (w : List E) (x : Option A.State) :
    A.toUnarySystem.word w x = A.toPartial.totalRun w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    change A.toUnarySystem.word w (A.operation e x) =
      A.toPartial.totalRun w (A.toPartial.totalOperation e x)
    rw [A.toPartial_totalOperation, ih]

/-- A map of independently specified total models gives a totalized map between
their recovered partial systems, on the very same pointed state function. -/
def Hom.toTotalHom {A B : SeparatedTotalization E O} (f : A ⟶ B) :
    TotalHom A.toPartial B.toPartial where
  toFun := f.toFun
  map_none := f.map_none
  operation_comm e x := by
    rw [A.toPartial_totalOperation, B.toPartial_totalOperation]
    exact f.operation_comm e x
  observe_comm x := by
    rw [A.toPartial_totalObserve, B.toPartial_totalObserve]
    exact f.observe_comm x

end SeparatedTotalization

/-- Construction 9.19's total model built from the actual partial operations. -/
noncomputable def toSeparated (A : PartialUnarySystem E O) : SeparatedTotalization E O where
  State := A.State
  operation := A.totalOperation
  observe := A.totalObserve
  operation_none _ := rfl
  observe_none := rfl
  observe_some _ := rfl

/-- The recovered operations and observations agree as partial-system data. -/
theorem toSeparated_toPartial (A : PartialUnarySystem E O) :
    A.toSeparated.toPartial = A := by
  classical
  cases A with
  | mk S op obs =>
    change PartialUnarySystem.mk S (fun e x => Part.ofOption (op e x).toOption) obs = _
    congr 1
    funext e x
    exact Part.of_toOption _

/-- Construction 9.19: identify total models with the same raw carrier and equal operations and observations, independently of their proof fields. -/
private theorem separated_mk_eq {S : Type u} {op op' : E → Option S → Option S}
    {obs obs' : Option S → Option O} {hn hn' h₀ h₀' hs hs'}
    (hop : op = op') (hobs : obs = obs') :
    SeparatedTotalization.mk S op obs hn h₀ hs =
      SeparatedTotalization.mk S op' obs' hn' h₀' hs' := by
  subst op' obs'
  rfl

/-- Every independent total model is recovered as an equality of total-system data. -/
theorem SeparatedTotalization.toPartial_toSeparated (A : SeparatedTotalization E O) :
    A.toPartial.toSeparated = A := by
  have hop := funext fun e => funext (A.toPartial_totalOperation e)
  have hobs := funext A.toPartial_totalObserve
  cases A with
  | mk S op obs hbot hnone hsome =>
    exact separated_mk_eq hop hobs

/-- Extension of exact-domain maps gives Construction 9.19's functor into independent total models. -/
noncomputable def separatedTotalizationFunctor :
    PartialUnarySystem E O ⥤ SeparatedTotalization E O where
  obj := toSeparated
  map f := ⟨f.totalMap, rfl, f.totalMap_operation, f.toTotalHom.observe_comm⟩
  map_id _ := by apply SeparatedTotalization.Hom.ext; funext x; cases x <;> rfl
  map_comp _ _ := by apply SeparatedTotalization.Hom.ext; funext x; cases x <;> rfl

/-- Restricting an independent total arrow sends each ordinary state to its actual image. -/
theorem SeparatedTotalization.Hom.restrict_some {A B : SeparatedTotalization E O} (f : A ⟶ B)
    (x : A.State) : some (f.toTotalHom.restrict.toFun x) = f.toFun (some x) :=
  f.toTotalHom.restrict_some x

/-- Inverse functor built by restricting the independent total operations, observations and arrows. -/
noncomputable def separatedRestrictionFunctor :
    SeparatedTotalization E O ⥤ PartialUnarySystem E O where
  obj := SeparatedTotalization.toPartial
  map f := f.toTotalHom.restrict
  map_id A := by
    apply Hom.ext
    funext x
    exact Option.some.inj ((𝟙 A : A ⟶ A).restrict_some x)
  map_comp f g := by
    apply Hom.ext
    funext x
    apply Option.some.inj
    calc
      _ = g.toFun (f.toFun (some x)) := (f ≫ g).restrict_some x
      _ = g.toFun (some (f.toTotalHom.restrict.toFun x)) := congrArg g.toFun (f.restrict_some x).symm
      _ = _ := (g.restrict_some _).symm

/-- Evaluation of Construction 9.19's inverse functor at any ordinary state. -/
theorem separatedRestrictionFunctor_map_some {A B : SeparatedTotalization E O} (f : A ⟶ B)
    (x : A.State) : some ((separatedRestrictionFunctor.map f).toFun x) = f.toFun (some x) :=
  f.restrict_some x

/-- Construction 9.19: transport between partial systems with the same carrier acts as the identity on each original state. -/
private theorem partial_eqToHom_apply {A B : PartialUnarySystem E O} (h : A = B) (x : A.State) :
    (eqToHom h : A ⟶ B).toFun x = cast (congrArg PartialUnarySystem.State h) x := by
  subst B
  rfl

/-- Construction 9.19: equality transport between separated total models retains the actual pointed state. -/
private theorem separated_eqToHom_apply {A B : SeparatedTotalization E O} (h : A = B)
    (x : Option A.State) : (eqToHom h : A ⟶ B).toFun x =
      cast (congrArg (fun T : SeparatedTotalization E O => Option T.State) h) x := by
  subst B
  rfl

/-- Extension followed by restriction is strictly the identity on partial systems and their maps. -/
theorem separatedTotalization_comp_restriction :
    (separatedTotalizationFunctor (E := E) (O := O)) ⋙ separatedRestrictionFunctor = 𝟭 _ := by
  refine CategoryTheory.Functor.ext toSeparated_toPartial ?_
  intro A B f
  apply Hom.ext
  funext x
  change _ = (eqToHom (toSeparated_toPartial B).symm).toFun
    (f.toFun ((eqToHom (toSeparated_toPartial A)).toFun x))
  rw [partial_eqToHom_apply, partial_eqToHom_apply]
  exact Option.some.inj (separatedRestrictionFunctor_map_some (separatedTotalizationFunctor.map f) x)

/-- Restriction followed by extension is strictly the identity on independent total models and maps. -/
theorem separatedRestriction_comp_totalization :
    (separatedRestrictionFunctor (E := E) (O := O)) ⋙ separatedTotalizationFunctor = 𝟭 _ := by
  refine CategoryTheory.Functor.ext SeparatedTotalization.toPartial_toSeparated ?_
  intro A B f
  apply SeparatedTotalization.Hom.ext
  funext x
  change _ = (eqToHom B.toPartial_toSeparated.symm).toFun
    (f.toFun ((eqToHom A.toPartial_toSeparated).toFun x))
  rw [separated_eqToHom_apply, separated_eqToHom_apply]
  cases x with
  | none => exact f.map_none.symm
  | some x => exact separatedRestrictionFunctor_map_some f x

end PartialUnarySystem

end SHIGURE.QuotientsSymmetry
