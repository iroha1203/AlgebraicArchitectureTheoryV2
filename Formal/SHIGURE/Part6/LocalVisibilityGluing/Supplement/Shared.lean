import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Local

/-! # Extracting all selected shared values

Setting 20.24 and the public compatibility requirement of Construction 20.21.

## Implementation notes

Whenever a single shared reading is available from both endpoints,
the selected product is available by componentwise decoding. The
existence of the decoders is used only in the proof of compatibility.
The decision procedures evaluate the original readings directly.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j a
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J)

/-- Every selection preserves the two endpoint extraction equations. -/
theorem available (h : M.Available) (s : Finset J) :
    S.Available (M.r s) (M.u s) := by
  intro d
  obtain ⟨l, t, hl, ht⟩ := h.1 d
  have hf := fun j : s => h.2 j.val d
  refine ⟨fun y => (l y.1, fun j => (hf j).choose (y.2 j)),
    fun y => (t y.1, fun j => (hf j).choose_spec.choose (y.2 j)), ?_, ?_⟩
  · funext x
    exact Prod.ext (congrFun hl x)
      (funext fun j => congrFun (hf j).choose_spec.choose_spec.1 x)
  · funext x
    exact Prod.ext (congrFun ht x)
      (funext fun j => congrFun (hf j).choose_spec.choose_spec.2 x)

variable [DecidableEq I] [DecidableEq E]
variable {A : J → Type a} (initial : Publication S) (c : ∀ j, Reading X W (A j))

/-- Build Setting 20.24 directly from patch and overlap instructions. -/
def ofReadings : Menu S J where
  initial := initial
  extra j := Reading.publish S (c j)

/-- Construction 20.21 for the initial data supplies all that is needed
to ensure compatibility for the generated menu. -/
theorem ofReadings_available (h : S.Available initial.r initial.u) :
    (ofReadings initial c).Available :=
  ⟨h, fun j => Publication.available_withCopies S (c j).localPart (c j).sharedPart⟩

/-- For primitive readings, compatibility holds after every selection. -/
theorem selected_available (h : S.Available initial.r initial.u) (s : Finset J) :
    S.Available ((ofReadings initial c).r s) ((ofReadings initial c).u s) :=
  (ofReadings initial c).available (ofReadings_available initial c h) s

end SHIGURE.LocalVisibility.Supplement.Menu
