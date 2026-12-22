import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientDescent
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientAlgebras

/-! # Gluing independent polynomial quotient graphs into algebra-sheaf morphisms

## Implementation notes

Fix any simultaneous free cover. Its frames only identify local observations
with functions on the principal opens. Compatibility asks for equality on
the actual pairwise intersections, tested on the restrictions of global
functions. The sheaf condition gives the unique morphism on every open.
It recovers every original finite test on each chart. Since every pair of
ambient modules admits a cover, no cover or frame enters the object data.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation.Cover

open SchemeDescent SchemeDescent.AffineAlgebraIdeals

noncomputable section

variable {R : Type u} [CommRing R] {P Q : Presentation R} (C : Cover P Q)

/-- Each chart has its own free quotient graph, with independent local data. -/
abbrev Family :=
  ∀ i : C.opens, Equation.Graph (C.input i).free (C.output i).free

/-- The actual ring maps on the open sets, computed from the local free tables. -/
def maps (L : C.Family) (i : C.opens) :
    Affine.Sections R Q.Coord i.val →+* Affine.Sections R P.Coord i.val :=
  (C.input i).onSections (C.output i) (L i)

/-- Agreement on overlaps of the open cover, stated before any global map exists. -/
def Compatible (L : C.Family) : Prop :=
  Affine.Compatible (fun i : C.opens => i.val) (C.maps L)

/-- Forgetting frame coordinates to local functions is faithful. -/
theorem maps_injective : Function.Injective C.maps := by
  intro L K h
  funext i
  exact (C.input i).onSections_injective (C.output i) (congrFun h i)

/-- All original membership and operation tables restricted to the free charts. -/
def read (G : Graph P Q) : C.Family :=
  fun i => (C.input i).restrict (C.output i) G

/-- Restriction of the global algebra-sheaf morphism is the actual local
polynomial substitution, on every local function. -/
theorem maps_read (G : Graph P Q) (i : C.opens) :
    C.maps (C.read G) i = Affine.localMap R (Graph.algebraEquiv P Q G) i.val := by
  rw [Graph.algebraEquiv_apply]
  exact (C.input i).onSections_restrict (C.output i) G

/-- Frame changes cannot spoil compatibility of localizations. -/
theorem compatible_read (G : Graph P Q) : C.Compatible (C.read G) := by
  unfold Compatible
  rw [funext (C.maps_read G), Graph.algebraEquiv_apply]
  exact Affine.compatible_localMap (fun i : C.opens => i.val) G.pull

/-- The original cover really covers the spectrum, in the indexed form used by gluing. -/
theorem spans_range : Ideal.span (Set.range (fun i : C.opens => i.val)) = ⊤ := by
  change Ideal.span (Set.range (Subtype.val : ↥(C.opens : Set R) → R)) = ⊤
  rw [Subtype.range_val]
  exact C.spans

/-- Test the coefficient map on all scalar sections. This is a separate condition from
agreement on intersections for arbitrary local ring homomorphisms. -/
def PreservesScalars {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : R) (z : Affine.Sections R A f →+* Affine.Sections R B f) : Prop :=
  ∀ r, z (algebraMap A (Affine.Sections R A f) (algebraMap R A r)) =
    algebraMap B (Affine.Sections R B f) (algebraMap R B r)

/-- A single polynomial chart map sends restricted scalars to the same scalars. -/
private theorem scalar {f : R} (B : Frame (P.change (Localization.Away f)))
    (D : Frame (Q.change (Localization.Away f)))
    (L : Equation.Graph B.free D.free) :
    PreservesScalars (A := Q.Coord) (B := P.Coord) f (B.onSections D L) := by
  intro r
  rw [← D.chartSections_coord, ← B.chartSections_coord, Frame.onSections_apply,
    Presentation.mapCoord_scalar, Presentation.mapCoord_scalar,
    D.coord.commutes, B.coord.commutes, L.pull.commutes]

/-- Every chart operation satisfies the coefficient test by polynomial evaluation. -/
theorem maps_preserve (L : C.Family) (i : C.opens) :
    PreservesScalars (A := Q.Coord) (B := P.Coord) i.val (C.maps L i) :=
  scalar (C.input i) (C.output i) (L i)

/-- Compatible local ring maps preserving scalars glue uniquely over the base scheme. -/
private theorem exists_unique_sheaf_hom {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    {ι : Type u} (f : ι → R) (h : Ideal.span (Set.range f) = ⊤)
    (z : ∀ i, Affine.Sections R A (f i) →+* Affine.Sections R B (f i))
    (overlap : Affine.Compatible f z)
    (coeff : ∀ i, PreservesScalars (A := A) (B := B) (f i) (z i)) :
    ∃! φ : Affine.sheaf R A ⟶ Affine.sheaf R B,
      ∀ i, Affine.localMap R φ (f i) = z i := by
  obtain ⟨g, hg, hu⟩ := Affine.glue f h z overlap coeff
  refine ⟨algebraSheafMap (.of R) A g, hg, ?_⟩
  intro φ hφ
  obtain ⟨k, rfl⟩ := (Affine.homs R A B).surjective φ
  rw [Affine.homs_apply] at hφ ⊢
  rw [hu k hφ]

/-- Theorem 22.2a(3). The compatible free graph tables glue uniquely to a map
of the actual quasi-coherent quotient algebras over the coefficient spectrum. -/
theorem glue (L : C.Family) (h : C.Compatible L) :
    ∃! φ : Q.algebra ⟶ P.algebra,
      ∀ i : C.opens, Affine.localMap R φ i.val = C.maps L i := by
  exact exists_unique_sheaf_hom (A := Q.Coord) (B := P.Coord) (fun i : C.opens => i.val)
    C.spans_range (C.maps L) h (C.maps_preserve L)

/-- The actual algebra-sheaf morphism is characterized equivalently by the
original frame tests. -/
theorem read_iff (G : Graph P Q) (L : C.Family) :
    C.read G = L ↔ ∀ i : C.opens,
      Affine.localMap R (Graph.algebraEquiv P Q G) i.val = C.maps L i := by
  constructor
  · rintro rfl i
    exact (C.maps_read G i).symm
  · intro h
    exact C.maps_injective (funext fun i => (C.maps_read G i).trans (h i))

/-- Compatible chart families recover exactly one global finite graph. -/
theorem assemble (L : C.Family) (h : C.Compatible L) :
    ∃! G : Graph P Q, C.read G = L := by
  obtain ⟨φ, hφ, hu⟩ := C.glue L h
  obtain ⟨G, rfl⟩ := (Graph.algebraEquiv P Q).surjective φ
  exact ⟨G, (C.read_iff G L).mpr hφ, fun H hH =>
    (Graph.algebraEquiv P Q).injective (hu _ ((C.read_iff H L).mp hH))⟩

/-- Local-to-global reconstruction without identifying global records up
to a further change of bases. -/
def equiv : Graph P Q ≃ {L : C.Family // C.Compatible L} :=
  Equiv.ofBijective (fun G => ⟨C.read G, C.compatible_read G⟩) (by
    constructor
    · intro G H e
      exact (C.assemble (C.read H) (C.compatible_read H)).unique (congrArg Subtype.val e) rfl
    · intro L
      obtain ⟨G, hG, _⟩ := C.assemble L.val L.property
      exact ⟨G, Subtype.ext hG⟩)

/-- From independent free presentations all the way to actual algebra-sheaf
maps, with both round trips on the original data. -/
def sheafEquiv : {L : C.Family // C.Compatible L} ≃ (Q.algebra ⟶ P.algebra) :=
  C.equiv.symm.trans (Graph.algebraEquiv P Q)

/-- Every local map is reproduced exactly, even on nonglobal local functions. -/
theorem sheafEquiv_map (L : {L : C.Family // C.Compatible L}) (i : C.opens) :
    Affine.localMap R (C.sheafEquiv L) i.val = C.maps L.val i :=
  (C.read_iff (C.equiv.symm L) L.val).mp (congrArg Subtype.val (C.equiv.apply_symm_apply L)) i

/-- Changing the chosen simultaneous cover preserves the assembled global
morphism. The new readings use the new frames on all new charts. -/
theorem independent (D : Cover P Q) (L : {L : C.Family // C.Compatible L}) :
    D.sheafEquiv (D.equiv (C.equiv.symm L)) = C.sheafEquiv L :=
  congrArg (Graph.algebraEquiv P Q) (D.equiv.symm_apply_apply _)

end

end SHIGURE.Reconstruction.ProjectiveEquation.Cover
