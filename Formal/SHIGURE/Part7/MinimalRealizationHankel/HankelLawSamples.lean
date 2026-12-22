import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelReconstruction

/-! # Checking the written Laws on the short columns of the Hankel image

In the reconstruction of Theorem 23.10, a source state is tested on the
short reachable columns, whereas fixed input and output ports are tested
on their standard generators. The length bound applies to these columns.
The expressions on which the two sides are evaluated can have any length.

## Implementation notes

The map onto the image is epic in the category of module sheaves. Cancel
this map and use the two coproduct decompositions. This works before any
pivot has been chosen and avoids assuming surjectivity on global sections.
-/

namespace SHIGURE.MinimalScheme.HankelTable

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}}
variable {p q n : S → ℕ} {d : ℕ} {k : Type u}

/-- The indices of the generators at each kind of source port. -/
def ColumnIndex (Op : S → S → Type u) (p q : S → ℕ) (d : ℕ) : LinearPort S → Type u
  | .state s => MinimalRing.InputCoordinate (Op := Op) p s d
  | .input s => ULift.{u} (Fin (p s))
  | .output s => ULift.{u} (Fin (q s))

/-- A written equation together with one of its source generators. -/
abbrev LawSample (P : LinearLawPresentation k Op) (p q : S → ℕ) (d : ℕ) :=
  Σ i : P.Index, ColumnIndex Op p q d (P.law i).source

/-- Finite words and finite fixed ports suffice at every source sort. -/
instance columnIndexFinite [Finite S] [∀ s t, Finite (Op s t)] (i : LinearPort S) :
    Finite (ColumnIndex Op p q d i) := by
  cases i <;> simp only [ColumnIndex] <;> infer_instance

/-- For a finite family of Laws there are only finitely many residuals. -/
theorem finite_law_samples [Finite S] [∀ s t, Finite (Op s t)]
    (P : LinearLawPresentation k Op) [Finite P.Index] (p q : S → ℕ) (d : ℕ) :
    Finite (LawSample P p q d) :=
  inferInstance

variable (a : HankelTable X Op p q d) (h : a.Shifts)

/-- A short column of the actual image, or a standard basis vector of a
fixed port. The scalar object is the structure module of the test scheme. -/
def generator : ∀ i, ColumnIndex Op p q d i →
    (SheafOfModules.unit X.ringCatSheaf ⟶ sheafAtPort (a.reconstruct h) i)
  | .state s, j => SheafOfModules.ιFree (R := X.ringCatSheaf) (ULift.up j.2) ≫
      wordColumn X p j.1 ≫ a.projection s
  | .input _, j => SheafOfModules.ιFree (R := X.ringCatSheaf) j
  | .output _, j => SheafOfModules.ιFree (R := X.ringCatSheaf) j

/-- The state generator is reached by executing the indicated short word
on the indicated input basis vector in the reconstructed system. -/
theorem generator_state (s : S) (j : MinimalRing.InputCoordinate (Op := Op) p s d) :
    a.generator h (.state s) j =
      SheafOfModules.ιFree (R := X.ringCatSheaf) (ULift.up j.2) ≫
        a.input j.1.1.1 ≫ evaluate (a.reconstruct h) j.1.1.2 := by
  rw [a.input_evaluate h j.1.1.2 j.1.2]
  rfl

/-- Agreement on these generators is agreement of the actual maps of sheaves. -/
theorem generator_ext (i : LinearPort S) {Y : X.Modules}
    {f g : sheafAtPort (a.reconstruct h) i ⟶ Y}
    (e : ∀ j, a.generator h i j ≫ f = a.generator h i j ≫ g) : f = g := by
  cases i with
  | input s =>
    apply Sigma.hom_ext
    exact e
  | output s =>
    apply Sigma.hom_ext
    exact e
  | state s =>
    apply (cancel_epi (a.projection s)).mp
    apply Sigma.hom_ext
    intro w
    apply Sigma.hom_ext
    rintro ⟨j⟩
    have hj := e ⟨w,j⟩
    change (SheafOfModules.ιFree (R := X.ringCatSheaf) (ULift.up j) ≫
      wordColumn X p w ≫ a.projection s) ≫ f = _ at hj
    simpa only [generator, Category.assoc] using hj

variable [CommRing k] (P : LinearLawPresentation k Op) (b : X ⟶ Spec (CommRingCat.of k))

/-- The difference of the two full expressions applied to a source generator. -/
def residual (j : LawSample P p q d) :
    SheafOfModules.unit X.ringCatSheaf ⟶ sheafAtPort (a.reconstruct h) (P.law j.1).target :=
  a.generator h _ j.2 ≫ evaluateSheafLinearExpression b (a.reconstruct h) (P.law j.1).left -
    a.generator h _ j.2 ≫ evaluateSheafLinearExpression b (a.reconstruct h) (P.law j.1).right

/-- Condition 3 of Theorem 23.10, checked at every designated generator.
A small family of Laws is allowed, without assuming its finiteness here. -/
theorem laws_iff_residuals :
    SatisfiesLinearLaws P b (a.reconstruct h) ↔ ∀ j, a.residual h P b j = 0 := by
  rw [satisfiesLinearLaws_iff_sheaf]
  constructor
  · intro he j
    rw [residual, he j.1, sub_self]
  · intro hr i
    apply a.generator_ext h (P.law i).source
    intro j
    exact sub_eq_zero.mp (hr ⟨i,j⟩)

/-- The three original reconstruction conditions, with the written Laws
tested on short columns and the input and output bases. -/
theorem valid_iff_residuals [Fintype S] [∀ s t, Finite (Op s t)]
    (a : HankelTable X Op p q (wordBound n)) :
    a.Valid (n := n) P b ↔ a.Minors n ∧
      ∃ h : a.Shifts, ∀ j, a.residual h P b j = 0 :=
  ⟨fun t => ⟨t.minors,t.shifts,(a.laws_iff_residuals t.shifts P b).mp t.laws⟩,
    fun ⟨hm,hs,hl⟩ => ⟨hm,hs,(a.laws_iff_residuals hs P b).mpr hl⟩⟩

end

end SHIGURE.MinimalScheme.HankelTable
