import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueryWords
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelPortPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FreeSheafLinearMatrices

/-!
# The finite family of public queries

Corollary 20.17 collects the selected word readouts of Construction 20.1
into one observation and identifies its answers with exactly the public
entries used in Theorems 23.9 and 23.10.

## Implementation notes

The named coordinates on source and target ports give a bijection even
for arbitrary proposed scalar arrays, prior to the three tests. No state
coordinates occur in either direction of the bijection.
-/

namespace SHIGURE.MinimalScheme.QueryPath

open AlgebraicGeometry CategoryTheory
open SHIGURE.Minimal SHIGURE.PolynomialRealizations

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X Y : Scheme.{u}} {p q : S → ℕ} {d : ℕ}

/-- Every question specifies its typed word, an input basis vector, and
an output coordinate. The cutoff is the actual length bound. -/
abbrev Index (Op : S → S → Type u) (p q : S → ℕ) (d : ℕ) :=
  Σ s t : S, {w : Word Op s t // w.length ≤ d} × Fin (p s) × Fin (q t)

/-- Translation to the signature of Construction 20.1 preserves the
number of operations exactly. -/
theorem word_length {s t : S} (w : Word Op s t) :
    @Quiver.Path.length _ (OperationWord.quiver (signature Op)) s t (word w) = w.length := by
  induction w with
  | nil => rfl
  | snoc w e ih => exact congrArg Nat.succ ih

/-- The full list of scalar answers of Construction 20.1, bundled
as an invariant section on the entire category of linear systems. -/
def queries (X : Scheme.{u}) (Op : S → S → Type u) (p q : S → ℕ) (d : ℕ) :
    ((Functor.const (LinearSystem X Op p q)).obj
      (Index Op p q d → ↑(X.presheaf.obj (.op ⊤)))).sections :=
  Query.bundle (Z := fun _ : Index Op p q d => ↑(X.presheaf.obj (.op ⊤)))
    (fun j => reading X j.2.2.1.1 j.2.2.2.1 j.2.2.2.2)

/-- The array returned by that section on one system, with explicit
global coefficient ring and the original length cutoff. -/
def responses (A : LinearSystem X Op p q) (d : ℕ) : Index Op p q d → Γ(X, ⊤) :=
  (queries X Op p q d).val A

/-- Read each scalar of each proposed word map from its named ports. -/
def coordinates (a : HankelTable X Op p q d) (j : Index Op p q (2 * d + 1)) : Γ(X, ⊤) :=
  portMatrix (a.entry j.2.2.1.1 j.2.2.1.2) ⊤ j.2.2.2.2 j.2.2.2.1

/-- Assemble the free port maps from an arbitrary array of scalar
answers over the given test scheme. -/
def assemble (v : Index Op p q (2 * d + 1) → Γ(X, ⊤)) : HankelTable X Op p q d where
  entry {s t} w hw := (freeSheafLinearMapMatrixEquiv X (p s) (q t)).symm
    (Matrix.of fun j i => v ⟨s, t, ⟨w, hw⟩, i, j⟩)

/-- Finiteness follows from Part 2's finite typed words, even when
some ports are empty and no questions use those coordinates. -/
theorem finite_index [Finite S] [∀ s t, Finite (Op s t)] (d : ℕ) : Finite (Index Op p q d) := by
  letI (s t : S) : Finite {w : Word Op s t // w.length ≤ d} :=
    finite_bounded_words d s t
  infer_instance

/-- The component of the bundled observation is the indicated matrix entry. -/
theorem responses_apply (A : LinearSystem X Op p q) (j : Index Op p q d) :
    responses A d j = portMatrix (publicWord A j.2.2.1.1) ⊤ j.2.2.2.2 j.2.2.2.1 :=
  reading_eq j.2.2.1.1 j.2.2.2.1 j.2.2.2.2 A

/-- Naturality under every structure map, in particular an isomorphism,
is the section condition on the bundle of Construction 20.1. -/
theorem responses_map {A B : LinearSystem X Op p q} (f : A ⟶ B) (d : ℕ) :
    responses A d = responses B d :=
  (queries X Op p q d).property f

/-- An arbitrary scheme morphism takes each answer to its image under
the homomorphism of global section rings. -/
theorem responses_pullback (f : Y ⟶ X) (A : LinearSystem X Op p q) (d : ℕ) :
    responses (pullbackSystem f A) d = fun j => f.appTop (responses A d j) := by
  funext j
  rw [responses_apply, responses_apply, publicWord_pullback]
  exact congrArg (fun M => M j.2.2.2.2 j.2.2.2.1)
    (portMatrix_pullback f (publicWord A j.2.2.1.1) ⊤)

/-- The named section matrix is precisely the free-sheaf classification
of Part 3 on the whole test scheme. -/
theorem portMatrix_global {m n : ℕ} (f : freeModule X m ⟶ freeModule X n) :
    portMatrix f ⊤ = freeSheafLinearMapMatrixEquiv X m n f := by
  ext j i
  exact (freeSheafLinearMapMatrix_globalBasis X m n f j i).symm

/-- Recover the original map on every word by assembling its coordinates. -/
theorem assemble_coordinates (a : HankelTable X Op p q d) : assemble (coordinates a) = a := by
  apply HankelTable.ext
  intro s t w hw
  apply (freeSheafLinearMapMatrixEquiv X (p s) (q t)).injective
  simp only [assemble, Equiv.apply_symm_apply]
  exact portMatrix_global (a.entry w hw)

/-- Each proposed scalar entry is reproduced, without any realization
hypothesis or choice of coordinates on an internal state. -/
theorem coordinates_assemble (v : Index Op p q (2 * d + 1) → Γ(X, ⊤)) :
    coordinates (assemble (X := X) (d := d) v) = v := by
  funext j
  simp only [coordinates, assemble, portMatrix_global, Equiv.apply_symm_apply]
  rfl

/-- The scalar arrays and the raw sheaf tables are equivalent. -/
def coordinateEquiv (X : Scheme.{u}) (Op : S → S → Type u) (p q : S → ℕ) (d : ℕ) :
    HankelTable X Op p q d ≃ (Index Op p q (2 * d + 1) → Γ(X, ⊤)) where
  toFun := coordinates
  invFun := assemble
  left_inv := assemble_coordinates
  right_inv := coordinates_assemble

/-- This bijection commutes with arbitrary coefficient changes on
candidate arrays, before any of the realization tests. -/
theorem coordinates_pullback (f : Y ⟶ X) (a : HankelTable X Op p q d) :
    coordinates (a.pullback f) = fun j => f.appTop (coordinates a j) := by
  funext j
  exact congrArg (fun M => M j.2.2.2.2 j.2.2.2.1)
    (portMatrix_pullback f (a.entry j.2.2.1.1 j.2.2.1.2) ⊤)

/-- The inverse comparison is natural on arbitrary proposed scalar data. -/
theorem assemble_pullback (f : Y ⟶ X) (v : Index Op p q (2 * d + 1) → Γ(X, ⊤)) :
    (assemble (X := X) (d := d) v).pullback f =
      assemble (X := Y) (d := d) (fun j => f.appTop (v j)) := by
  apply (coordinateEquiv Y Op p q d).injective
  change coordinates _ = coordinates _
  rw [coordinates_pullback, coordinates_assemble, coordinates_assemble]

/-- Public tables enter this bijection by evaluating exactly the same
word, input and output queries. -/
theorem responses_table (A : LinearSystem X Op p q) (d : ℕ) :
    responses A (2 * d + 1) = coordinates (publicTable A d) :=
  funext (fun j => responses_apply A j)

/-- At any cutoff the full array is equivalent to all the corresponding
sheaf maps, including those involving a zero input or output rank. -/
theorem responses_eq_iff {A B : LinearSystem X Op p q} :
    responses A d = responses B d ↔
      ∀ {s t} (w : Word Op s t), w.length ≤ d → publicWord A w = publicWord B w := by
  constructor
  · intro h s t w hw
    apply portMatrix_ext
    ext j i
    have e := congrFun h ⟨s, t, ⟨w, hw⟩, i, j⟩
    rw [responses_apply, responses_apply] at e
    exact e
  · intro h
    funext j
    rw [responses_apply, responses_apply, h _ j.2.2.1.2]

/-- Corollary 20.17. The full query family through twice the total
rank minus one determines the unique system isomorphism. -/
theorem unique_iso_iff_responses [Fintype S] [∀ s t, Finite (Op s t)]
    {k : Type u} [CommRing k] {P : LinearLawPresentation k Op}
    {n : S → ℕ} {b : X ⟶ Spec (CommRingCat.of k)}
    (C D : MinimalRealization P p q n b) (hpos : 0 < ∑ s, n s) :
    (∃ φ : C ≅ D, ∀ ψ : C ≅ D, ψ = φ) ↔
      responses C.obj (2 * (∑ s, n s) - 1) = responses D.obj (2 * (∑ s, n s) - 1) := by
  rw [responses_eq_iff, ← minimal_iso_iff_bounded C D hpos]
  exact ⟨fun ⟨e, _⟩ => ⟨e⟩, fun ⟨e⟩ => ⟨e, fun ψ => minimal_iso_unique C D ψ e⟩⟩

end

end SHIGURE.MinimalScheme.QueryPath
