import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveBoundedCoherence

/-! # Restriction squares for the affine bounded equivalence

## Implementation notes

Start with the strict semantic restriction between the designated
Part 3 categories. Its identity, composition and scheme change become
natural isomorphisms between affine tables. Keep both paths through
the two middle presentations in the interchange diagram.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges DeclarationContext
open SheafPolynomial.Selection Transport CategoryTheory.Functor
open SheafPolynomial.ModelTable (boundedNativeRestriction boundedNativeRestriction_id
  boundedNativeRestriction_comp boundedNativeRestriction_pullback)

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]
  {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {U V W : DeclarationContext P}

/-- Assembly compares the affine reduct with the actual bounded declaration functor. -/
def boundedRestrictionAssembly (R : Type u) [CommRing R] (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedRestriction R h rank d ⋙
        boundedAssembly R (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) ≅
      boundedAssembly R (Selected.theory V) rank d ⋙
        boundedNativeRestriction (Spec (.of R)) h rank d :=
  assemblySquare (boundedAssembly R (Selected.theory V) rank d)
    (boundedNativeRestriction (Spec (.of R)) h rank d) (boundedReadingAssembly R _ _ _)

/-- Reading the original declaration functor produces the same affine restriction. -/
def boundedReadingRestriction (R : Type u) [CommRing R] (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedReading R (Selected.theory V) rank d ⋙ boundedRestriction R h rank d ≅
      boundedNativeRestriction (Spec (.of R)) h rank d ⋙
        boundedReading R (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) :=
  readingSquare (boundedReadingAssembly R (Selected.theory V) rank d)
    (boundedNativeRestriction (Spec (.of R)) h rank d) (boundedReading R _ _ _)

/-- The complete identity restriction is carried to its semantic equality by assembly. -/
theorem boundedRestrictionId_map (R : Type u) [CommRing R] (U : DeclarationContext P)
    (rank : Selected.SortName U → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature U)) :
    isoWhiskerRight (boundedRestrictionId R U rank d)
        (boundedAssembly R (Selected.theory U) rank d) =
      boundedRestrictionAssembly R (le_refl U) rank d ≪≫
        isoWhiskerLeft (boundedAssembly R (Selected.theory U) rank d)
          (eqToIso (boundedNativeRestriction_id (Spec (.of R)) U rank d)) :=
  unitComparison_map_iso (boundedAssemblyReading R (Selected.theory U) rank d)
    (boundedReadingAssembly R (Selected.theory U) rank d) bounded_triangle
    (eqToIso (boundedNativeRestriction_id (Spec (.of R)) U rank d))

/-- Reading preserves the identity comparison at the specified degree caps. -/
theorem boundedRestrictionId_read (R : Type u) [CommRing R] (U : DeclarationContext P)
    (rank : Selected.SortName U → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature U)) :
    isoWhiskerLeft (boundedReading R (Selected.theory U) rank d)
        (boundedRestrictionId R U rank d) =
      boundedReadingRestriction R (le_refl U) rank d ≪≫
        isoWhiskerRight (eqToIso (boundedNativeRestriction_id (Spec (.of R)) U rank d))
          (boundedReading R (Selected.theory U) rank d) :=
  unitComparison_read_iso (boundedFullyFaithful R (Selected.theory U) rank d)
    (boundedAssemblyReading R (Selected.theory U) rank d)
    (boundedReadingAssembly R (Selected.theory U) rank d) bounded_triangle
    (eqToIso (boundedNativeRestriction_id (Spec (.of R)) U rank d))

/-- Assembly of a double restriction retains the specific middle comparison. -/
theorem boundedRestrictionComp_map (R : Type u) [CommRing R] (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W)) :
    let r := rank ∘ (Selected.namesOfLE k).onSort
    let b := degrees k d
    isoWhiskerRight (boundedRestrictionComp R h k rank d)
        (boundedAssembly R (Selected.theory U) (r ∘ (Selected.namesOfLE h).onSort) (degrees h b)) ≪≫
        boundedRestrictionAssembly R (h.trans k) rank d =
      isoWhiskerLeft (boundedRestriction R k rank d) (boundedRestrictionAssembly R h r b) ≪≫
        isoWhiskerRight (boundedRestrictionAssembly R k rank d)
          (boundedNativeRestriction (Spec (.of R)) h r b) ≪≫
          isoWhiskerLeft (boundedAssembly R (Selected.theory W) rank d)
            (eqToIso (boundedNativeRestriction_comp (Spec (.of R)) h k rank d)) :=
  compositeComparison_map_iso (boundedAssembly R (Selected.theory W) rank d)
    (boundedNativeRestriction (Spec (.of R)) k rank d)
    (boundedNativeRestriction (Spec (.of R)) h _ _) (boundedReadingAssembly R _ _ _)
    (boundedReadingAssembly R _ _ _)
    (eqToIso (boundedNativeRestriction_comp (Spec (.of R)) h k rank d))

/-- Reading the two restrictions equals reading the composite semantic comparison. -/
theorem boundedRestrictionComp_read (R : Type u) [CommRing R] (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W)) :
    let r := rank ∘ (Selected.namesOfLE k).onSort
    let b := degrees k d
    isoWhiskerLeft (boundedReading R (Selected.theory W) rank d)
        (boundedRestrictionComp R h k rank d) ≪≫
        boundedReadingRestriction R (h.trans k) rank d =
      isoWhiskerRight (boundedReadingRestriction R k rank d) (boundedRestriction R h r b) ≪≫
        isoWhiskerLeft (boundedNativeRestriction (Spec (.of R)) k rank d)
          (boundedReadingRestriction R h r b) ≪≫
          isoWhiskerRight (eqToIso (boundedNativeRestriction_comp (Spec (.of R)) h k rank d))
            (boundedReading R (Selected.theory U) (r ∘ (Selected.namesOfLE h).onSort) (degrees h b)) :=
  compositeComparison_read_iso (boundedReadingAssembly R (Selected.theory W) rank d)
    (boundedNativeRestriction (Spec (.of R)) k rank d)
    (boundedNativeRestriction (Spec (.of R)) h _ _) (boundedReadingAssembly R _ _ _)
    (boundedReading R _ _ _) (eqToIso (boundedNativeRestriction_comp (Spec (.of R)) h k rank d))

/-- Assembly of the local interchange recovers the strict interchange
of bounded sheaf models after the two changes of presentation. -/
theorem boundedRestrictionChange_map (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V))
    (f : Spec (.of S) ⟶ Spec (.of R)) :
    let r := rank ∘ (Selected.namesOfLE h).onSort
    let b := degrees h d
    isoWhiskerRight (boundedRestrictionChange h rank d f)
        (boundedAssembly S (Selected.theory U) r b) ≪≫
      isoWhiskerLeft (boundedPullback f (Selected.theory V) rank d)
        (boundedRestrictionAssembly S h rank d) ≪≫
      isoWhiskerRight (boundedPullbackAssembly (T := Selected.theory V) f rank d)
        (boundedNativeRestriction (Spec (.of S)) h rank d) =
    isoWhiskerLeft (boundedRestriction R h rank d)
        (boundedPullbackAssembly (T := Selected.theory U) f r b) ≪≫
      isoWhiskerRight (boundedRestrictionAssembly R h rank d) (sheafPolynomialModelPullback f) ≪≫
      isoWhiskerLeft (boundedAssembly R (Selected.theory V) rank d)
        (eqToIso (boundedNativeRestriction_pullback h rank d f)) :=
  interchangeComparison_map_iso (boundedAssembly R (Selected.theory V) rank d)
    (boundedNativeRestriction (Spec (.of R)) h rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback f) (boundedNativeRestriction (Spec (.of S)) h rank d)
    (boundedReadingAssembly R (Selected.theory U) _ _)
    (boundedReadingAssembly S (Selected.theory V) rank d)
    (boundedReadingAssembly S (Selected.theory U) _ _)
    (eqToIso (boundedNativeRestriction_pullback h rank d f))

/-- Reading the same interchange in the original categories gives the
two routes between actual affine algebra-test presentations. -/
theorem boundedRestrictionChange_read (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V))
    (f : Spec (.of S) ⟶ Spec (.of R)) :
    let r := rank ∘ (Selected.namesOfLE h).onSort
    let b := degrees h d
    isoWhiskerLeft (boundedReading R (Selected.theory V) rank d)
        (boundedRestrictionChange h rank d f) ≪≫
      isoWhiskerRight (boundedReadingPullback (T := Selected.theory V) f rank d)
        (boundedRestriction S h rank d) ≪≫
      isoWhiskerLeft (sheafPolynomialModelPullback f) (boundedReadingRestriction S h rank d) =
    isoWhiskerRight (boundedReadingRestriction R h rank d)
        (boundedPullback f (Selected.theory U) r b) ≪≫
      isoWhiskerLeft (boundedNativeRestriction (Spec (.of R)) h rank d)
        (boundedReadingPullback (T := Selected.theory U) f r b) ≪≫
      isoWhiskerRight (eqToIso (boundedNativeRestriction_pullback h rank d f))
        (boundedReading S (Selected.theory U) r b) :=
  interchangeComparison_read_iso (boundedReadingAssembly R (Selected.theory V) rank d)
    (boundedNativeRestriction (Spec (.of R)) h rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback f) (boundedNativeRestriction (Spec (.of S)) h rank d)
    (boundedReadingAssembly R (Selected.theory U) _ _)
    (boundedReadingAssembly S (Selected.theory V) rank d)
    (boundedReading S (Selected.theory U) _ _)
    (eqToIso (boundedNativeRestriction_pullback h rank d f))

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
