import Formal.SHIGURE.Part6.OccurrenceIdentity.ProductReadings
import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextCongruence

/-! # Aliases, transformations and interpretation tags (Example 17.13)

## Implementation notes

The four occurrences are pairs of a stage and a name. The first coordinate
also serves as the interpretation tag in the last example. The unary operation
advances to stage one and leaves the name alone. Using a Chapter 1 quantity
with a separate fixed sort puts its graph in the records and its reading in
the vocabulary. An external observation alone would omit the graph.
The alias request is switched off for the name-reading problem, since it
would require two different names to have the same initial reading.
-/

namespace SHIGURE.Occurrence.Aliases

universe u

/-- Example 17.13 uses an occurrence sort and a fixed quantity sort. -/
inductive Kind where
  | point | value

open Kind

/-- Chapter 1 signature for the transformation and its measured quantity. -/
abbrev sig : Signature where
  SortType := Kind
  Total := Unit
  Partial := Empty
  Quantity := Unit
  Rel := Empty
  totalArity _ := ⟨[point], point⟩
  partialArity := Empty.elim
  quantityArity _ := ⟨[point], value⟩
  relInputs := Empty.elim

/-- The model of Example 17.13 reads zero before the transformation and one after it. -/
abbrev model : Structure sig where
  carrier
    | point => Fin 2 × Fin 2
    | value => Fin 2
  total _ z := (1, z.head.2)
  quantity _ z := z.head.1
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p

/-- Setting 17.5 with an optional request to identify the two input aliases. -/
def records (merge : Bool) : Complete model where
  fixed := {value}
  quantity_fixed _ := rfl
  request
    | point => fun x y => merge = true ∧ x = (0, 0) ∧ y = (0, 1)
    | value => fun _ _ => False
  extra _ _ _ := False

/-- The two inputs of Example 17.13 have the same quantity and the indicated
outputs in the positive graph. Only the input pair is requested. -/
theorem alias_rows :
    model.quantity () (.cons (0, 0) .empty) = 0 ∧
    model.quantity () (.cons (0, 1) .empty) = 0 ∧
    (.cons (1, 0) (.cons (0, 0) .empty) : Assignment model.carrier [point, point]) ∈
      (records true).system.rows true (.graph (.total ())) ∧
    (.cons (1, 1) (.cons (0, 1) .empty) : Assignment model.carrier [point, point]) ∈
      (records true).system.rows true (.graph (.total ())) ∧
    (records true).system.request point (0, 0) (0, 1) ∧
    ¬ (records true).system.request point (1, 0) (1, 1) := by
  exact ⟨rfl, rfl, ⟨rfl, Part.mem_some _⟩, ⟨rfl, Part.mem_some _⟩,
    ⟨rfl, rfl, rfl⟩, fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h.2.1)⟩

/-- Example 17.13 (1). The two positive rows propagate the input request
to the outputs in the least functional family of Theorem 17.2. -/
theorem outputs_related : ((records true).system.closure point).r (1, 0) (1, 1) := by
  obtain ⟨_, _, hx, hy, hr, _⟩ := alias_rows
  apply (records true).system.closure_functional (.total ())
    (.cons (1, 0) (.cons (0, 0) .empty)) (.cons (1, 1) (.cons (0, 1) .empty)) hx hy
  intro s i
  cases i with
  | here => exact (records true).system.closure_extends point _ _ hr
  | there j => nomatch j

/-- The quantity on occurrences and the identity on its value sort. -/
def measure : ∀ s, model.carrier s → Fin 2
  | point => fun x => model.quantity () (.cons x .empty)
  | value => id

/-- In Example 17.13 all generated contexts depend only on the measured value.
The transformation sends every input to the same stage, regardless of its name. -/
theorem measure_agreement (merge : Bool) (s) (x y : model.carrier s)
    (h : measure s x = measure s y) :
    ((records merge).vocabulary.agreement s).r x y := by
  apply ((records merge).agreement_iff s x y).mpr
  intro Z f hf
  induction hf with
  | domain p => nomatch p
  | relation r => nomatch r
  | quantity q k =>
    cases k with
    | first => exact congrArg Part.some h
    | later _ rest => nomatch rest
  | fixed hs =>
    change _ = value at hs
    cases hs
    exact congrArg Part.some h
  | extra he => exact False.elim he
  | substOp e k _ ih =>
    cases e with
    | partialOp p => nomatch p
    | total t =>
      cases k with
      | first =>
        simp only [Structure.applyOp, Part.bind_some]
        exact ih _ _ rfl
      | later _ rest => nomatch rest
    | quantity q =>
      cases k with
      | first =>
        simp only [Structure.applyOp, Part.bind_some]
        exact ih _ _ h
      | later _ rest => nomatch rest

/-- Example 17.13 (1). The alias request is realized by a sound identification,
including the output pair forced by functionality. -/
theorem aliases_sound :
    (records true).vocabulary.Sound (records true).system (records true).vocabulary.agreement := by
  apply ((records true).sound_iff _).mpr
  refine ⟨?_, (records true).agreement_functional, fun _ _ _ h => h⟩
  intro s x y h
  cases s with
  | point =>
    obtain ⟨_, rfl, rfl⟩ := h
    exact measure_agreement true point _ _ rfl
  | value => exact False.elim h

/-- Example 17.13 (2). Preserving the quantity alone forces separation of
the endpoints, independently of any other readings or operation laws. -/
theorem separated_of_preserves_quantity (θ : Setoid (model.carrier point))
    (h : θ ≤ Setoid.ker (measure point)) (x : Fin 2) :
    ¬ θ.r (0, x) (model.total () (.cons (0, x) .empty)) :=
  fun e => (by decide : (0 : Fin 2) ≠ 1) (h e)

/-- Example 17.13 (2). The generated quantity reading distinguishes each
input from its transformed output, with or without the alias request. -/
theorem transformation (merge : Bool) (x : Fin 2) :
    let u : model.carrier point := (0, x)
    let v := model.total () (.cons u .empty)
    model.quantity () (.cons u .empty) = 0 ∧ model.quantity () (.cons v .empty) = 1 ∧
    ¬ ((records merge).vocabulary.agreement point).r u v := by
  refine ⟨rfl, rfl, separated_of_preserves_quantity _ ?_ x⟩
  intro a b h
  have e := ((records merge).agreement_iff point _ _).mp h _ _ (.quantity () (.first .empty))
  exact Part.some_injective e

/-- Example 17.13 (2). Every identification preserving the chosen evaluations
separates the endpoints of the actual Chapter 1 operation. -/
theorem separated_of_le_agreement (merge : Bool) (θ : Setoid (model.carrier point))
    (h : θ ≤ (records merge).vocabulary.agreement point) (x : Fin 2) :
    ¬ θ.r (0, x) (model.total () (.cons (0, x) .empty)) :=
  fun e => (transformation merge x).2.2 (h e)

/-- Initial reading of Example 17.13 (3). A name forgets its interpretation.
Fixed values are read unchanged. -/
def name : ∀ s, model.carrier s → Fin 2
  | point => Prod.snd
  | value => id

/-- Auxiliary attribute of Example 17.13 (3). Only occurrences require a tag. -/
def tag : ∀ s, model.carrier s → Fin 2
  | point => Prod.fst
  | value => fun _ => 0

/-- Example 17.13 (3). An attribute giving evaluation separation must
distinguish the two interpretations of each name. -/
theorem attribute_ne {U : Kind → Type u} (a : ∀ s, model.carrier s → U s)
    (h : (records false).vocabulary.Separates (records false).system name a) (x : Fin 2) :
    a point (0, x) ≠ a point (1, x) := by
  intro e
  apply separated_of_le_agreement false (products name a point) (h.2 point) x
  exact (joint_iff _ _ _ _).mpr ⟨rfl, e⟩

/-- Example 17.13 (3). A constant auxiliary attribute leaves just the name,
which fails the evaluation problem of Setting 17.9. -/
theorem name_fails :
    ¬ (records false).vocabulary.Separates (records false).system name (fun _ _ => ()) :=
  fun h => attribute_ne _ h 0 rfl

/-- The product in Example 17.13 (3) recovers the original occurrence or fixed value. -/
theorem tagged_injective (s) (x y : model.carrier s) :
    (joint (name s) (tag s)).r x y → x = y := by
  rw [joint_iff]
  cases s with
  | point => exact fun h => Prod.ext h.2 h.1
  | value => exact fun h => h.1

/-- Example 17.13 (3). The name and tag together satisfy all of Definition 17.4. -/
theorem tagged_sound :
    (records false).vocabulary.SoundProduct (records false).system name tag := by
  apply ((records false).sound_iff _).mpr
  refine ⟨?_, ?_, fun s x y h => (tagged_injective s x y h) ▸
    ((records false).vocabulary.agreement s).refl x⟩
  · intro s x y h
    cases s with
    | point => exact False.elim (Bool.false_ne_true h.1)
    | value => exact False.elim h
  · intro e x y hx hy h
    have ht : x.tail = y.tail := Assignment.ext fun i => tagged_injective _ _ _ (h i)
    have he : x.head = y.head :=
      Part.mem_unique (show x.head ∈ model.applyOp e y.tail from ht ▸ hx.2) hy.2
    exact he ▸ (products name tag e.arity.output).refl x.head

/-- Example 17.13 (3). The two-valued tag achieves evaluation separation
and resolves each collision of the two interpretations under the initial reading. -/
theorem tagged_separates :
    (records false).vocabulary.Separates (records false).system name tag ∧
    ∀ x : Fin 2, name point (0, x) = name point (1, x) ∧
      ¬ (joint (name point) (tag point)).r (0, x) (1, x) := by
  refine ⟨tagged_sound.separates, fun x => ⟨rfl, fun h => ?_⟩⟩
  exact attribute_ne tag tagged_sound.separates x ((joint_iff _ _ _ _).mp h).2

end SHIGURE.Occurrence.Aliases
