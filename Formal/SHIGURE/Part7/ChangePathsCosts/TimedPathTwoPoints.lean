import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathComparisons

/-! # Two different automorphisms of the same named carrier (Theorem E.6)

## Implementation notes

In this example the two-element carrier has no fixed identification and no
additional structure. Its automorphisms are the endomorphisms of the corresponding
object in the core of types. We also exhibit the failure of fullness for the
functor that retains its name and only its identity comparison.
-/

namespace SHIGURE.TimedPaths.Examples

open CategoryTheory SHIGURE.SemanticChanges

/-- The unstructured carrier underlying the two-point example. -/
def pair : ModelGroupoid Type := ⟨Bool⟩

/-- An isomorphism cannot send both named elements to the same value. -/
theorem bool_iso_cases (f : Bool ≅ Bool) : f = Iso.refl Bool ∨ f = swap := by
  have h : f.hom false ≠ f.hom true := fun he => Bool.false_ne_true (f.toEquiv.injective he)
  cases h₀ : f.hom false <;> cases h₁ : f.hom true
  · exact (h (h₀.trans h₁.symm)).elim
  · left
    apply Iso.ext
    ext b
    cases b
    · exact h₀
    · exact h₁
  · right
    apply Iso.ext
    ext b
    cases b
    · exact h₀
    · exact h₁
  · exact (h (h₀.trans h₁.symm)).elim

/-- Genuine inequality of the two automorphisms, witnessed at the first element. -/
theorem swap_ne_id : swap ≠ Iso.refl Bool := by
  intro he
  exact Bool.false_ne_true (congrArg (fun f : Bool ≅ Bool => f.hom false) he).symm

/-- The endomorphism type in the ambient comparison groupoid has exactly two elements. -/
def automorphisms : Bool ≃ (pair ⟶ pair) where
  toFun b := if b then ⟨swap⟩ else 𝟙 pair
  invFun f := f.iso.hom false
  left_inv b := by cases b <;> rfl
  right_inv f := by
    rcases f with ⟨f⟩
    rcases bool_iso_cases f with h | h <;> subst f <;> rfl

/-- The complete comparison table, with neither duplicate entries nor missing arrows. -/
theorem two_point_table :
    ([𝟙 pair, (⟨swap⟩ : pair ⟶ pair)]).Nodup ∧
      ∀ f : pair ⟶ pair, f ∈ [𝟙 pair, ⟨swap⟩] := by
  constructor
  · have h : 𝟙 pair ≠ (⟨swap⟩ : pair ⟶ pair) :=
      fun he => swap_ne_id (congrArg CoreHom.iso he.symm)
    simp [h]
  · intro f
    obtain ⟨b, rfl⟩ := automorphisms.surjective f
    cases b <;> simp [automorphisms]

/-- The table containing only the identity still presents the same carrier. -/
def identityOnly : Discrete Unit ⥤ ModelGroupoid Type :=
  Discrete.functor fun _ => pair

/-- Theorem E.6, first supplement. Retaining one identity comparison fails fullness
even at the single object in the image. -/
theorem identityOnly_not_full : ¬ identityOnly.Full := by
  intro h
  let k := Discrete.mk ()
  let f : identityOnly.obj k ⟶ identityOnly.obj k := ⟨swap⟩
  obtain ⟨g, hg⟩ := identityOnly.map_surjective f
  rw [Subsingleton.elim g (𝟙 k), identityOnly.map_id] at hg
  exact swap_ne_id (congrArg CoreHom.iso hg.symm)

open SHIGURE.ConstrainedChanges

/-- The same two-element carrier under either of two names. Maps use the original
functions on the carrier, so the name can change under isomorphism. -/
abbrev Tagged := InducedCategory Type (fun _ : Bool => Bool)

/-- Retain the chosen name as part of the object. -/
def named (b : Bool) : Tagged := b

/-- Renaming acts as the identity bijection on the unstructured carrier. -/
def renameIso (a b : Bool) : named a ≅ named b :=
  InducedCategory.isoMk (Iso.refl Bool)

/-- The empty family of rules still allows the length-zero path groupoid. -/
def noTaggedRules : Discrete Empty ⥤ ChangeGroupoid Tagged :=
  Discrete.functor fun z => z.elim

/-- Both endpoint pins specify the first name. The vertex may carry the other name. -/
def taggedPath (b : Bool) :
    GeneralFixedPath noTaggedRules 0 (fun _ : Bool => 0) (fun _ => named false) :=
  generalFixedPathObj noTaggedRules _ _ _ (generalEmptyPath noTaggedRules ⟨named b⟩)
    (fun _ => renameIso b false)

/-- The specified family allows only the first name at the vertex. -/
abbrev OneName :=
  Named noTaggedRules 0 (fun _ : Bool => 0) (fun _ => named false)
    (fun x => x = named false) (fun _ => True)

/-- The two length-zero paths are isomorphic over both fixed pins. The specified
family includes one, while the renamed path is outside it. -/
theorem renamed_outside :
    Nonempty (taggedPath false ≅ taggedPath true) ∧
    (∃ x : OneName, x.val = taggedPath false) ∧ ¬ ∃ x : OneName, x.val = taggedPath true := by
  refine ⟨⟨asIso (assembleHom (x := taggedPath false) (y := taggedPath true)
    (fun _ => ⟨renameIso false true⟩, fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun _ => rfl⟩)⟩,
    ⟨⟨taggedPath false, fun _ => rfl, fun _ => trivial⟩, rfl⟩, ?_⟩
  rintro ⟨x, he⟩
  have h := x.property.1 0
  rw [he] at h
  exact Bool.false_ne_true h.symm

end SHIGURE.TimedPaths.Examples
