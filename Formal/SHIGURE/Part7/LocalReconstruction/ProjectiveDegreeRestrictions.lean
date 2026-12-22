import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveBoundedEmbeddings
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveChangeSquares

/-! # Supported declarations on bounded finite projective carriers

## Implementation notes

The input linear map for a named inclusion is the one on module sheaves.
Its degree estimate is independent of the presentation, so it transports
to the projective graph category. The comparison functors transfer
the actual semantic unit, composition and interchange to the chosen
projective presentations. The two forgetful squares identify these
changes with restriction of the graph functors to the independently
specified rank and degree conditions.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges DeclarationContext
open SheafPolynomial.Selection

noncomputable section

open Transport
open SheafPolynomial.ModelTable (boundedNativeRestriction boundedNativeRestriction_forget
  boundedNativeRestriction_id boundedNativeRestriction_comp boundedNativeRestriction_pullback)

variable {R S L : Type u} [CommRing R] [CommRing S] [CommRing L]
  {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {U V W : DeclarationContext P}

/-- Coefficient change on the bounded tables preserves the actual unit comparison. -/
def boundedPullbackId (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedPullback (𝟙 (Spec (.of R))) T rank d ≅ 𝟭 _ :=
  unitComparison (boundedAssemblyReading R T rank d)
    (sheafPolynomialModelPullbackId (Spec (.of R)))

/-- The comparison for two successive coefficient changes at the prescribed bounds. -/
def boundedPullbackComp (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)
    (f : Spec (.of S) ⟶ Spec (.of R)) (g : Spec (.of L) ⟶ Spec (.of S)) :
    boundedPullback f T rank d ⋙ boundedPullback g T rank d ≅
      boundedPullback (g ≫ f) T rank d :=
  compositeComparison (boundedAssembly R T rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback g) (boundedReadingAssembly S T rank d)
    (boundedReading L T rank d) (sheafPolynomialModelPullbackComp f g)

/-- The Part 3 reduct keeps the designated ranks and degree caps.
The change of presentation is handled by the two independent degree tests. -/
theorem restriction_bounds (h : U ≤ V) {rank : Selected.SortName V → ℕ}
    {d : SheafPolynomialDegreeBounds (Selected.signature V)}
    (A : ModelTable R (Selected.theory V)) (ha : bounds R (Selected.theory V) rank d A) :
    bounds R (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d)
      ((restriction R h).obj A) := by
  obtain ⟨hr, hd⟩ := (bounds_iff R _ _ _ A).mp ha
  exact (bounds_read_iff R (Selected.theory U) _ _
    ((SheafContextFamilies.contextRestrictionFunctor h).obj A.assemble)).mpr
      ⟨congrArg (fun r => r ∘ (Selected.namesOfLE h).onSort) hr,
        context_degrees h A.assemble hd⟩

/-- Restriction on the full category of bounded scalar-extension tables,
using only the given declaration inclusion and the numerical labels. -/
def boundedRestriction (R : Type u) [CommRing R] (h : U ≤ V) (rank : Selected.SortName V → ℕ)
    (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    Bounded R (Selected.theory V) rank d ⥤
      Bounded R (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) :=
  boundedAssembly R (Selected.theory V) rank d ⋙
    boundedNativeRestriction (Spec (.of R)) h rank d ⋙
      boundedReading R (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d)

/-- The reduct commutes with forgetting the two constraints on all comparisons. -/
theorem boundedRestriction_forget (R : Type u) [CommRing R] (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedRestriction R h rank d ⋙
        (bounds R (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d)).ι =
      (bounds R (Selected.theory V) rank d).ι ⋙ restriction R h :=
  forget_transfer (boundedAssembly_forget R (T := Selected.theory V) rank d)
    (boundedNativeRestriction_forget (Spec (.of R)) h rank d)
    (boundedReading_forget R (T := Selected.theory U) _ _)

/-- Selecting graphs with inherited degrees gives exactly the same restricted functor. -/
theorem boundedRestriction_eq_lift (R : Type u) [CommRing R] (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedRestriction R h rank d =
      (bounds R (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d)).lift
        ((bounds R (Selected.theory V) rank d).ι ⋙ restriction R h)
        (fun A => restriction_bounds h A.obj A.property) :=
  SheafPolynomial.forget_injective (boundedRestriction_forget R h rank d)

/-- The identity inclusion gives the original comparison with the assembled tables. -/
def boundedRestrictionId (R : Type u) [CommRing R] (U : DeclarationContext P)
    (rank : Selected.SortName U → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature U)) :
    boundedRestriction R (le_refl U) rank d ≅ 𝟭 _ :=
  unitComparison (boundedAssemblyReading R (Selected.theory U) rank d)
    (eqToIso (boundedNativeRestriction_id (Spec (.of R)) U rank d))

/-- Two consecutive restrictions retain the same primitive labels and
the original comparison of the two affine presentations. -/
def boundedRestrictionComp (R : Type u) [CommRing R] (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W)) :
    boundedRestriction R k rank d ⋙
      boundedRestriction R h (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d) ≅
      boundedRestriction R (h.trans k) rank d :=
  compositeComparison (boundedAssembly R (Selected.theory W) rank d)
    (boundedNativeRestriction (Spec (.of R)) k rank d)
    (boundedNativeRestriction (Spec (.of R)) h (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d))
    (boundedReadingAssembly R (Selected.theory V) _ _)
    (boundedReading R (Selected.theory U) _ _)
    (eqToIso (boundedNativeRestriction_comp (Spec (.of R)) h k rank d))

/-- Theorem 22.2a(3). Every affine coefficient change commutes with the
bounded restriction, naturally in all primitive-preserving linear maps. -/
def boundedRestrictionChange (h : U ≤ V) (rank : Selected.SortName V → ℕ)
    (d : SheafPolynomialDegreeBounds (Selected.signature V)) (f : Spec (.of S) ⟶ Spec (.of R)) :
    boundedRestriction R h rank d ⋙
      boundedPullback f (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) ≅
      boundedPullback f (Selected.theory V) rank d ⋙ boundedRestriction S h rank d :=
  interchangeComparison (boundedAssembly R (Selected.theory V) rank d)
    (boundedNativeRestriction (Spec (.of R)) h rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback f) (boundedNativeRestriction (Spec (.of S)) h rank d)
    (boundedReadingAssembly R (Selected.theory U) _ _)
    (boundedReadingAssembly S (Selected.theory V) rank d)
    (boundedReading S (Selected.theory U) _ _)
    (eqToIso (boundedNativeRestriction_pullback h rank d f))

/-- With two successive inclusions, the comparison on bounded projective
tables retains the intermediate presentation before transporting the
direct restriction across the affine coefficient change. -/
def boundedRestrictionCompChange (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W))
    (f : Spec (.of S) ⟶ Spec (.of R)) :
    (boundedRestriction R k rank d ⋙
      boundedRestriction R h (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d)) ⋙
      boundedPullback f (Selected.theory U) (rank ∘ (Selected.namesOfLE (h.trans k)).onSort)
        (degrees (h.trans k) d) ≅
      boundedPullback f (Selected.theory W) rank d ⋙ boundedRestriction S (h.trans k) rank d :=
  Functor.isoWhiskerRight (boundedRestrictionComp R h k rank d) _ ≪≫
    boundedRestrictionChange (h.trans k) rank d f

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
