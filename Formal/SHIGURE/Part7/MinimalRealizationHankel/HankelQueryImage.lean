import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueries
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelLawEquations
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelGrassmann

/-!
# The exact image of the public queries of Corollary 20.17

For every test scheme the public observation has exactly the scalar
arrays which pass the minor, shift and Law tests of Theorem 23.10.
Those tests use only the fixed ports and invertible minor charts.

## Implementation notes

The observation is the restriction of the bundled queries of Part 6
to the actual category of minimal objects. Inverting the coordinate
bijection recovers the sheaf maps on the ports. The images of their
Hankel maps give the reconstructed states without a global basis.
-/

namespace SHIGURE.MinimalScheme.QueryPath

open AlgebraicGeometry CategoryTheory SHIGURE.Minimal

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X Y : Scheme.{u}} {k : Type u} [CommRing k]
variable [Fintype S] [∀ s t, Finite (Op s t)]
variable {P : LinearLawPresentation k Op} {p q n : S → ℕ}
variable {b : X ⟶ Spec (CommRingCat.of k)}

/-- Scalar arrays of Corollary 20.17. The exact cutoff is identified
by `publicTable_length` for every positive total rank. -/
abbrev Answers (X : Scheme.{u}) (Op : S → S → Type u) (p q n : S → ℕ) :=
  Index Op p q (2 * wordBound n + 1) → ↑(X.presheaf.obj (.op ⊤))

/-- The invariant public observation on the category of minimal objects. -/
def observation (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (b : X ⟶ Spec (CommRingCat.of k)) :
    MinimalRealization P p q n b ⥤ Discrete (Answers X Op p q n) :=
  (minimalRealizationProperty (p := p) (q := q) P n b).ι ⋙
    Query.observation (queries X Op p q (2 * wordBound n + 1))

/-- The observed scalar array, before any reconstruction. -/
def answers (C : MinimalRealization P p q n b) : Answers X Op p q n :=
  ((observation P p q n b).obj C).as

/-- The image construction takes the candidate array, the positive
total rank and the three intrinsic tests as its only inputs. -/
def restore (v : Answers X Op p q n) (hpos : 0 < ∑ s, n s)
    (h : (assemble (X := X) (d := wordBound n) v).Valid (n := n) P b) :
    MinimalRealization P p q n b :=
  (assemble v).realize hpos h

omit [∀ s t, Finite (Op s t)] in
/-- On every object the observation gives the coordinates of its public table. -/
theorem answers_table (C : MinimalRealization P p q n b) :
    answers C = coordinates (publicTable C.obj (wordBound n)) :=
  responses_table C.obj _

omit [∀ s t, Finite (Op s t)] in
/-- Pullback transports every answer through the actual map of global sections. -/
theorem answers_pullback (f : Y ⟶ X) (C : MinimalRealization P p q n b) :
    answers ((minimalRealizationPullback P p q n f).obj C) = fun j => f.appTop (answers C j) :=
  responses_pullback f C.obj _

/-- The observation of the restored object is the original scalar array. -/
theorem answers_restore (v : Answers X Op p q n) (hpos : 0 < ∑ s, n s)
    (h : (assemble (X := X) (d := wordBound n) v).Valid (n := n) P b) :
    answers (restore v hpos h) = v := by
  rw [answers_table, restore, HankelTable.publicTable_realize, coordinates_assemble]

/-- Corollary 20.17. The image consists exactly of the arrays satisfying
the three tests of Theorem 23.10, including the original Laws. -/
theorem mem_image_iff (v : Answers X Op p q n) (hpos : 0 < ∑ s, n s) :
    v ∈ Set.range (answers : MinimalRealization P p q n b → _) ↔
      (assemble (X := X) (d := wordBound n) v).Valid (n := n) P b := by
  constructor
  · rintro ⟨C, rfl⟩
    rw [answers_table, assemble_coordinates]
    exact publicTable_valid C hpos
  · intro h
    exact ⟨restore v hpos h, answers_restore v hpos h⟩

/-- The same image criterion with the literal bound of Corollary 20.17.
Each answer at that bound is exactly one entry of the indicated port
matrix, with the corresponding typed path and length witness. -/
theorem exact_image_iff (hpos : 0 < ∑ s, n s)
    (v : Index Op p q (2 * (∑ s, n s) - 1) → Γ(X, ⊤)) :
    (∃ C : MinimalRealization P p q n b, responses C.obj (2 * (∑ s, n s) - 1) = v) ↔
      ∃ a : HankelTable X Op p q (wordBound n), a.Valid (n := n) P b ∧
        ∀ j : Index Op p q (2 * (∑ s, n s) - 1),
          v j = portMatrix
            (a.entry j.2.2.1.1 (j.2.2.1.2.trans (publicTable_length hpos).ge))
            ⊤ j.2.2.2.2 j.2.2.2.1 := by
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨publicTable C.obj (wordBound n), publicTable_valid C hpos,
      fun j => responses_apply C.obj j⟩
  · rintro ⟨a, ha, he⟩
    obtain ⟨C, rfl⟩ := (a.valid_iff_exists hpos).mp ha
    exact ⟨C, funext fun j => (responses_apply C.obj j).trans (he j).symm⟩


/-- A comparison between objects producing the same scalar array
exists uniquely. -/
theorem unique_iso_iff_answers (C D : MinimalRealization P p q n b)
    (hpos : 0 < ∑ s, n s) :
    (∃ φ : C ≅ D, ∀ ψ : C ≅ D, ψ = φ) ↔ answers C = answers D := by
  have h := unique_iso_iff_responses C D hpos
  rw [← publicTable_length hpos] at h
  exact h

/-- The same image is characterized on invertible minor opens by the
matrix equations computed from the proposed array. -/
theorem mem_image_iff_charts (v : Answers X Op p q n) (hpos : 0 < ∑ s, n s) :
    v ∈ Set.range (answers : MinimalRealization P p q n b → _) ↔
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
        ∃ c : HankelTable.Pivots Op p q n (wordBound n),
          (assemble (X := X) (d := wordBound n) v).ChartTests U c P b := by
  rw [mem_image_iff v hpos]
  exact HankelTable.valid_iff_charts _

/-- Recovery uses the actual image sheaves without a global frame. The
result has a unique comparison to every system with those answers. -/
theorem restore_from_charts (v : Answers X Op p q n) (hpos : 0 < ∑ s, n s)
    (hc : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ c : HankelTable.Pivots Op p q n (wordBound n),
        (assemble (X := X) (d := wordBound n) v).ChartTests U c P b) :
    ∃ C : MinimalRealization P p q n b, answers C = v ∧
      (∀ s, C.obj.carrier s = (assemble (X := X) (d := wordBound n) v).state s) ∧
      ∀ D : MinimalRealization P p q n b, answers D = v →
        ∃ φ : C ≅ D, ∀ ψ : C ≅ D, ψ = φ := by
  have h : (assemble (X := X) (d := wordBound n) v).Valid (n := n) P b :=
    (HankelTable.valid_iff_charts (P := P) (b := b) (n := n) _).mpr hc
  refine ⟨restore v hpos h, answers_restore v hpos h, fun _ => rfl, ?_⟩
  intro D hD
  exact (unique_iso_iff_answers _ _ hpos).mpr ((answers_restore v hpos h).trans hD.symm)


omit [∀ s t, Finite (Op s t)] in
/-- A candidate array in the image remains there for every change of
the test scheme, including nonflat coefficient maps. -/
theorem image_pullback (f : Y ⟶ X) (v : Answers X Op p q n)
    (h : v ∈ Set.range (answers : MinimalRealization P p q n b → _)) :
    (fun j => f.appTop (v j)) ∈
      Set.range (answers : MinimalRealization P p q n (f ≫ b) → _) := by
  obtain ⟨C, rfl⟩ := h
  exact ⟨_, answers_pullback f C⟩

/-- Reconstructing the transported scalar values gives a system uniquely
isomorphic to the pullback of the original reconstruction. -/
theorem restore_pullback (f : Y ⟶ X) (v : Answers X Op p q n) (hpos : 0 < ∑ s, n s)
    (h : (assemble (X := X) (d := wordBound n) v).Valid (n := n) P b) :
    let v' : Answers Y Op p q n := fun j => f.appTop (v j)
    let h' : (assemble (X := Y) (d := wordBound n) v').Valid (n := n) P (f ≫ b) :=
      (mem_image_iff v' hpos).mp (image_pullback f v ((mem_image_iff v hpos).mpr h))
    let C := restore v' hpos h'
    let D := (minimalRealizationPullback P p q n f).obj (restore v hpos h)
    ∃ φ : C ≅ D, ∀ ψ : C ≅ D, ψ = φ := by
  apply (unique_iso_iff_answers _ _ hpos).mpr
  rw [answers_restore, answers_pullback, answers_restore]

/-- After a change of the written coefficients the image is the same
image computed over the composite base map. -/
theorem image_mapScalars_iff {k' : Type u} [CommRing k'] (c : k →+* k')
    (b' : X ⟶ Spec (CommRingCat.of k')) (v : Answers X Op p q n) (hpos : 0 < ∑ s, n s) :
    v ∈ Set.range (answers : MinimalRealization (P.mapScalars c) p q n b' → _) ↔
      v ∈ Set.range (answers : MinimalRealization P p q n
        (b' ≫ Spec.map (CommRingCat.ofHom c)) → _) := by
  rw [mem_image_iff v hpos, mem_image_iff v hpos]
  exact HankelTable.valid_mapScalars_iff P p q n c b' _


end

end SHIGURE.MinimalScheme.QueryPath
