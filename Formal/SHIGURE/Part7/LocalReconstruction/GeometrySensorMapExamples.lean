import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySensorMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData

/-! # Comparisons of signed observations and partial laws (Example 22.2b)

## Implementation notes

The two branches test opposite signs of the same identification. Either
branch may annotate an input, so changing the annotation and exchanging
the branches independently keep every answer fixed. A single exact test
would leave no second accepted annotation. Only the first input is
designated and annotated. The second separates forward preservation of
evaluation from forward preservation of detection on the same carriers.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.Detectors

open Circuit

/-- The second input can acquire a value and a detection independently.
The designated input always evaluates both terms to the same value. -/
def law (r : Role) (extended detected : Bool) : Equations laws :=
  { equations with
    role := fun _ => r
    specified := fun _ x => x = false
    eval := fun _ _ x y => (x = false ∨ extended = true) ∧ x = y
    detector := fun _ => false
    detects := fun _ l x => l = false ∧ (x = false ∨ detected = true) }

/-- The positive relation query fixes the Atom even when the second sign varies. -/
def signed (a sign : Bool) : Datum Bool :=
  [(.related a a, true), (.identified a a, sign)]

/-- The first branch and the annotated branch are independent choices. -/
def tests (a first note : Bool) : Sensors Bool laws where
  code _ l := if l then .reject else
    .either (.exactly (signed a first)) (.exactly (signed a (!first)))
  answers _ l d := l = false ∧ (signed a false = d ∨ signed a true = d)
  sample _ x := if x then none else some (signed a note)

/-- Both branch orders and both annotations give correct answers on the law inputs. -/
theorem tests_valid (a first note : Bool) (r : Role) (e p : Bool) :
    (tests a first note).Valid (law r e p) where
  bits _ l d := by
    cases l
    · change (false = false ∧ (signed a false = d ∨ signed a true = d)) ↔
        signed a first = d ∨ signed a (!first) = d
      cases first
      · exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
      · exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩
    · exact ⟨fun h => False.elim (Bool.false_ne_true h.1.symm),
        fun h => False.elim (Code.reject_never d h)⟩
  input _ x d h l := by
    cases x
    · cases Option.some.inj h
      refine ⟨fun b => ⟨b.1, ?_⟩, fun b => ⟨b.1, Or.inl rfl⟩⟩
      cases note
      · exact Or.inl rfl
      · exact Or.inr rfl
    · contradiction

/-- All variants occur in complete records. Constant unit readings give actual
nonzero residuals. Omitting both equation demands and their visibility frees the role. -/
theorem endpoints_valid (m : Mode) (r : Role) (e p a first note : Bool) :
    Entries.Valid { (exampleRecord m ℤ).data with
      equations := law r e p
      sensors := tests a first note
      context := { context ℤ with read := fun _ _ => (1 : ℤ) }
      coverage := { coverage ℤ with
        required := fun _ n => match n with
          | .equation _ _ => False
          | _ => True
        visible := fun _ n => match n with
          | .equation _ _ => False
          | _ => True } } true := by
  refine { (exampleRecord m ℤ).valid with
    equations := ⟨fun _ _ _ _ _ h k => h.2.symm.trans k.2,
      fun _ x hx => ⟨x, ⟨Or.inl hx, rfl⟩, ⟨Or.inl hx, rfl⟩⟩⟩
    sensors := tests_valid a first note r e p
    sound := fun _ _ _ _ _ => ⟨(), false, one_ne_zero (α := ℤ)⟩
    context := ⟨arrows_valid, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
    coverage := ?_
    role := fun _ => ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩ }
  intro d hd
  change d = cover at hd
  subst d
  exact ⟨(coverage_valid ℤ cover rfl).1, fun _ h => Or.inl ⟨(), h⟩, fun _ _ => trivial⟩

/-- The Atom transposition carries every leaf and the nonempty input annotation. -/
theorem preserves_swap :
    (tests false false false).Preserves (tests true false false)
      (Equiv.swap false true) (LawMap.identity laws) where
  code _ l := by cases l <;> rfl
  sample _ x d h := by
    cases x
    · cases Option.some.inj h
      rfl
    · contradiction

/-- The object map transports the configuration by the same Atom swap as the probes. -/
def swapObject (o : Tagged) : Tagged := (o.1.transport (Equiv.swap false true), o.2)

/-- At the undesignated input evaluation and detection can grow independently.
The declared role must agree exactly, with the same quantities throughout. -/
theorem law_iff (r s : Role) (e p u v : Bool) :
    (LawMap.identity laws).Preserves swapObject (law r e p) quantities (law s u v) quantities ↔
      r = s ∧ (e = true → u = true) ∧ (p = true → v = true) := by
  constructor
  · intro h
    refine ⟨h.role (), fun b => ?_, fun b => ?_⟩
    · exact (h.eval () false true true ⟨Or.inr b, rfl⟩).1.resolve_left (Ne.symm Bool.false_ne_true)
    · exact (h.detects () false true ⟨rfl, Or.inr b⟩).2.resolve_left (Ne.symm Bool.false_ne_true)
  · rintro ⟨hr, he, hp⟩
    exact { LawMap.preserves_id (law r e p) quantities with
      role := fun _ => hr
      eval := fun _ _ _ _ h => ⟨h.1.imp_right he, h.2⟩
      detects := fun _ _ _ h => ⟨h.1, h.2.imp_right hp⟩ }

/-- Extending evaluation or detection is allowed only forwards.
Changing just the role from required to optional fails. -/
theorem law_pair :
    let f := LawMap.identity laws
    let a := law .required false false
    let b := law .required true false
    let c := law .required false true
    f.Preserves swapObject a quantities b quantities ∧
    ¬ f.Preserves swapObject b quantities a quantities ∧
    f.Preserves swapObject a quantities c quantities ∧
    ¬ f.Preserves swapObject c quantities a quantities ∧
    ¬ f.Preserves swapObject a quantities (law .optional false false) quantities := by
  simp [law_iff]

/-- The selected detector accepts the transported signed observation on the
transported object. Changing the negative sign loses the match, and leaving
the Atom unchanged loses acceptance. -/
theorem observation_pair :
    let c := (swapObject (marked true false, false)).1
    (Matches (signed true false) c ∧
      (tests true false false).answers () false (signed true false)) ∧
    ¬ Matches (signed true true) c ∧
    ¬ (tests true false false).answers () false (signed false false) := by
  have h := tests_valid false false false .required false false
  have k := tests_valid true false false .required true false
  refine ⟨(preserves_swap.observation_iff h k () (law_pair.1.detector ())
    (c := marked true false) rfl (signed false false)).mpr ⟨?_, rfl, Or.inl rfl⟩, ?_, ?_⟩
  · refine (matches_cons _ _ _ _).mpr ⟨iff_of_true ⟨trivial, trivial, rfl, rfl, rfl⟩ rfl,
      (matches_cons _ _ _ _).mpr ⟨?_, matches_nil _⟩⟩
    exact iff_of_false (fun b => Bool.false_ne_true b.2.2.1) Bool.false_ne_true
  · intro m
    have b := (matches_iff (Equiv.swap false true) (signed false true) (marked true false)).mp m
    have i := b (.identified false false) true (List.mem_cons_of_mem _ List.mem_cons_self)
    exact Bool.false_ne_true (i.mpr rfl).2.2.1
  · rintro ⟨_, h | h⟩ <;> cases h

/-- Even with identical answers on all transported data, reversing the branches
alone or changing just the annotation defeats preservation. -/
theorem answers_insufficient :
    (∀ first note l d, (tests true first note).answers () l (move (Equiv.swap false true) d) ↔
      (tests false false false).answers () l d) ∧
    ¬ (tests false false false).Preserves (tests true true false)
      (Equiv.swap false true) (LawMap.identity laws) ∧
    ¬ (tests false false false).Preserves (tests true false true)
      (Equiv.swap false true) (LawMap.identity laws) := by
  refine ⟨fun _ _ l d => preserves_swap.answers_iff
    (tests_valid _ _ _ .required false false) (tests_valid _ _ _ .required false false) () l d,
    ?_, ?_⟩
  · intro h
    have b := h.code () false
    change Code.either (.exactly (signed true false)) (.exactly (signed true true)) =
      .either (.exactly (signed true true)) (.exactly (signed true false)) at b
    cases b
  · intro h
    have b := h.sample () false (signed false false) rfl
    change some (signed true true) = some (signed true false) at b
    cases b

end SHIGURE.Reconstruction.Geometry.Examples.Detectors
