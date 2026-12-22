import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueries
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelSharpness
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelRankExamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelReconstruction

/-!
# Tests of the image and the length bound in Corollary 20.17

An additional primitive Law removes the observed array of an actual
integer realization from the image. Over any nonzero coefficient ring,
the two realizations of Example 23.11 separate the uniform length bound
from the shorter family of public queries.

## Implementation notes

These examples use the bundled observations of Construction 20.1.
The failed Law is checked on the actual carrier. In the second example
the exhibited question uses the only input and output coordinates.
-/

namespace SHIGURE.MinimalScheme.QueryPath

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal SHIGURE.SchemeDescent

noncomputable section

universe u

/-- The only coordinate of the zero map on the free line is zero. -/
private theorem line_zero (X : Scheme.{u}) :
    portMatrix (0 : freeModule X 1 ⟶ freeModule X 1) ⊤ 0 0 = 0 := by
  let e := freeModuleSheafSectionsEquiv X ⊤ 1
  change e 0 0 = 0
  rw [map_zero]
  rfl

/-- The only coordinate of the identity on the free line is one. -/
private theorem line_one (X : Scheme.{u}) :
    portMatrix (𝟙 (freeModule X 1)) ⊤ 0 0 = 1 := by
  let e := freeModuleSheafSectionsEquiv X ⊤ 1
  change e (e.symm (Pi.single 0 1)) 0 = 1
  rw [e.apply_symm_apply, Pi.single_eq_same]

section Integer

open RankOneHankel Examples

/-- The same rank and ports as the idempotent example, with the Law
that forces the loop to be zero. -/
abbrev KilledFamily :=
  MinimalRealization (zeroLoopLaw ℤ) (fun _ => 1) (fun _ => 1) (fun _ => 1) (𝟙 integerScheme)

/-- The observed array of the identity loop belongs to the image with
the idempotence Law. It cannot be produced by any object over the zero
Law, as witnessed by the actual one-letter query. -/
theorem integer_image_test :
    responses fixed.obj 1 ∈ Set.range (fun C : Family => responses C.obj 1) ∧
      responses fixed.obj 1 ∉ Set.range (fun C : KilledFamily => responses C.obj 1) := by
  refine ⟨⟨fixed, rfl⟩, ?_⟩
  rintro ⟨C, he⟩
  let w : Word Loop () () := .snoc (.nil ()) ()
  let j : Index Loop (fun _ => 1) (fun _ => 1) 1 :=
    ⟨(), (), ⟨w, le_refl 1⟩, 0, 0⟩
  let r := reading (p := fun _ => 1) (q := fun _ => 1) integerScheme w 0 0
  have h : r.val C.obj = r.val fixed.obj := congrFun he j
  have hh : C.obj.operation (s := ()) (t := ()) () = 0 :=
    (satisfiesLinearLaws_iff_sheaf (zeroLoopLaw ℤ) (𝟙 integerScheme) _).mp C.property.2.1 ()
  have h₀ : r.val C.obj = (0 : Γ(integerScheme, ⊤)) := by
    unfold r w
    rw [reading_eq, publicWord, evaluate_snoc, hh, comp_zero, zero_comp, comp_zero]
    exact line_zero integerScheme
  have h₁ : r.val fixed.obj = (1 : Γ(integerScheme, ⊤)) := integer_query_test.2.1
  have ho := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom
    (h₁.symm.trans (h.symm.trans h₀))
  simp only [map_one, map_zero, one_ne_zero] at ho

end Integer

section Diagonal

open RankOneHankel DiagonalHankel

/-- Reading all entries of the complementary projectors passes the
rank test yet lies outside the scalar image for every choice of Laws.
The obstruction already occurs in the shift, before the Laws are read. -/
theorem complementary_outside (R : CommRingCat.{0}) [Nontrivial R]
    (P : LinearLawPresentation R Loop) :
    (table (Spec R) 0 1).Minors (fun _ => 1) ∧
      ¬ ∃ C : MinimalRealization P (fun _ => 2) (fun _ => 2) (fun _ => 1) (𝟙 (Spec R)),
        responses C.obj 1 = coordinates (table (Spec R) 0 1) := by
  refine ⟨table_minors _ _ _, ?_⟩
  rintro ⟨C, hc⟩
  have hp : 0 < ∑ _ : Unit, (1 : ℕ) := by simp
  have hb : wordBound (fun _ : Unit => 1) = 0 := by simp [wordBound]
  have hs := publicTable_shifts C.obj C.property.1 C.property.2.2 hp
  rw [hb] at hs
  have he : publicTable C.obj 0 = table (Spec R) 0 1 :=
    (coordinateEquiv (Spec R) Loop (fun _ => 2) (fun _ => 2) 0).injective
      ((responses_table C.obj 0).symm.trans hc)
  exact complementary_not_shifts R (he ▸ hs)

end Diagonal

section Length

open ShiftRegister

/-- Example 23.11 applied to the actual scalar questions of Corollary
20.17. All shorter arrays agree. A specified question at the cutoff
returns zero and one on two nonisomorphic minimal objects. -/
theorem sharp_queries (R : Type u) [CommRing R] [Nontrivial R] (N : ℕ) (hN : 0 < N) :
    let B := Spec (CommRingCat.of R)
    ∃ A D : MinimalRealization (noLaws R) ports ports (fun _ => N) (𝟙 B),
      (∀ d, d ≤ 2 * N - 2 → responses A.obj d = responses D.obj d) ∧
      (∃ j : Index Loop ports ports (2 * N - 1), j.2.2.1.1.length = 2 * N - 1 ∧
        responses A.obj (2 * N - 1) j = 0 ∧ responses D.obj (2 * N - 1) j = 1) ∧
      responses A.obj (2 * N - 1) ≠ responses D.obj (2 * N - 1) ∧
      ¬ Nonempty (A ≅ D) := by
  let B := Spec (CommRingCat.of R)
  obtain ⟨A, D, hshort, ⟨w, hw, hA, hD⟩, hne⟩ := sharpness R N hN
  refine ⟨A, D, ?_, ?_, ?_, hne⟩
  · intro d hd
    apply responses_eq_iff.mpr
    intro s t v hv
    exact (hshort v (hv.trans hd)).1
  · let j : Index Loop ports ports (2 * N - 1) :=
      ⟨⟨()⟩, ⟨()⟩, ⟨w, hw.le⟩, (0 : Fin 1), (0 : Fin 1)⟩
    refine ⟨j, hw, ?_, ?_⟩
    · rw [responses_apply]
      change portMatrix (publicWord A.obj w) ⊤ (0 : Fin 1) (0 : Fin 1) = 0
      rw [hA]
      exact line_zero B
    · rw [responses_apply]
      change portMatrix (publicWord D.obj w) ⊤ (0 : Fin 1) (0 : Fin 1) = 1
      rw [hD]
      exact line_one B
  · intro h
    have he := responses_eq_iff.mp h w hw.le
    exact line_ne_zero R (hD.symm.trans (he.symm.trans hA))

end Length


end

end SHIGURE.MinimalScheme.QueryPath
