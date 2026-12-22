import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveDegreeRestrictions

/-! # Affine coefficient comparisons at prescribed ranks and degrees

## Implementation notes

Apply the comparison squares to the equivalence on bounded models
itself. The middle presentation cancels by the specific recovery
isomorphism used to read the bounded arrows. Both directions of
the square therefore compare the original Part 3 unit and compositor
on the nose after transporting the model presentations.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations Transport

noncomputable section

variable {R S L : Type u} [CommRing R] [CommRing S] [CommRing L] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}

/-- The two presentation comparisons of the bounded equivalence satisfy
the assembly triangle by construction through the Hom equivalence. -/
theorem bounded_triangle (A : Bounded R T rank d) :
    (boundedAssembly R T rank d).map
        ((insertIdentity (boundedAssemblyReading R T rank d)).hom.app A) =
      (assemblySquare (boundedAssembly R T rank d) (𝟭 (SheafPolynomialModel (Spec (.of R)) T rank d))
        (boundedReadingAssembly R T rank d)).hom.app A :=
  assemblySquare_id (boundedFullyFaithful R T rank d) (boundedReadingAssembly R T rank d) A

/-- The change of base over a bounded table uses the actual model pullback. -/
def boundedPullbackAssembly (f : Spec (.of S) ⟶ Spec (.of R))
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedPullback f T rank d ⋙ boundedAssembly S T rank d ≅
      boundedAssembly R T rank d ⋙ sheafPolynomialModelPullback f :=
  assemblySquare (boundedAssembly R T rank d) (sheafPolynomialModelPullback f)
    (boundedReadingAssembly S T rank d)

/-- Reading the bounded pullback square retains the prescribed degrees. -/
def boundedReadingPullback (f : Spec (.of S) ⟶ Spec (.of R))
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedReading R T rank d ⋙ boundedPullback f T rank d ≅
      sheafPolynomialModelPullback f ⋙ boundedReading S T rank d :=
  readingSquare (boundedReadingAssembly R T rank d) (sheafPolynomialModelPullback f)
    (boundedReading S T rank d)

/-- Assembly of the affine unit is the Part 3 bounded unit after the assembly square. -/
theorem boundedPullbackId_map (A : Bounded R T rank d) :
    (boundedAssembly R T rank d).map ((boundedPullbackId R T rank d).hom.app A) =
      (boundedPullbackAssembly (T := T) (𝟙 (Spec (.of R))) rank d).hom.app A ≫
        (sheafPolynomialModelPullbackId _).hom.app (boundedAssemble A) :=
  unitComparison_map (boundedAssemblyReading R T rank d) (boundedReadingAssembly R T rank d)
    bounded_triangle (sheafPolynomialModelPullbackId _) A

/-- Reading the original unit recovers the local unit on the bounded presentations. -/
theorem boundedPullbackId_read (A : SheafPolynomialModel (Spec (.of R)) T rank d) :
    (boundedPullbackId R T rank d).hom.app ((boundedReading R T rank d).obj A) =
      (boundedReadingPullback (T := T) (𝟙 (Spec (.of R))) rank d).hom.app A ≫
        (boundedReading R T rank d).map ((sheafPolynomialModelPullbackId _).hom.app A) :=
  unitComparison_read (boundedFullyFaithful R T rank d) (boundedAssemblyReading R T rank d)
    (boundedReadingAssembly R T rank d) bounded_triangle (sheafPolynomialModelPullbackId _) A

/-- Assembly sends successive changes of base to the original bounded compositor. -/
theorem boundedPullbackComp_map (f : Spec (.of S) ⟶ Spec (.of R))
    (g : Spec (.of L) ⟶ Spec (.of S)) (A : Bounded R T rank d) :
    (boundedAssembly L T rank d).map ((boundedPullbackComp T rank d f g).hom.app A) ≫
        (boundedPullbackAssembly (T := T) (g ≫ f) rank d).hom.app A =
      (boundedPullbackAssembly (T := T) g rank d).hom.app ((boundedPullback f T rank d).obj A) ≫
        (sheafPolynomialModelPullback g).map
          ((boundedPullbackAssembly (T := T) f rank d).hom.app A) ≫
        (sheafPolynomialModelPullbackComp f g).hom.app (boundedAssemble A) :=
  compositeComparison_map (boundedAssembly R T rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback g) (boundedReadingAssembly S T rank d)
    (boundedReadingAssembly L T rank d) (sheafPolynomialModelPullbackComp f g) A

/-- The original bounded compositor agrees with the two successive reading squares. -/
theorem boundedPullbackComp_read (f : Spec (.of S) ⟶ Spec (.of R))
    (g : Spec (.of L) ⟶ Spec (.of S)) (A : SheafPolynomialModel (Spec (.of R)) T rank d) :
    (boundedPullbackComp T rank d f g).hom.app ((boundedReading R T rank d).obj A) ≫
        (boundedReadingPullback (T := T) (g ≫ f) rank d).hom.app A =
      (boundedPullback g T rank d).map ((boundedReadingPullback (T := T) f rank d).hom.app A) ≫
        (boundedReadingPullback (T := T) g rank d).hom.app
          ((sheafPolynomialModelPullback f).obj A) ≫
        (boundedReading L T rank d).map ((sheafPolynomialModelPullbackComp f g).hom.app A) :=
  compositeComparison_read (boundedReadingAssembly R T rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback g) (boundedReadingAssembly S T rank d)
    (boundedReading L T rank d) (sheafPolynomialModelPullbackComp f g) A

open CategoryTheory.Functor

variable (rank d)

/-- The two unit paths under assembly coincide as natural isomorphisms. -/
theorem boundedPullbackId_map_iso (R : Type u) [CommRing R] :
    isoWhiskerRight (boundedPullbackId R T rank d) (boundedAssembly R T rank d) =
      boundedPullbackAssembly (T := T) (𝟙 (Spec (.of R))) rank d ≪≫
        isoWhiskerLeft (boundedAssembly R T rank d) (sheafPolynomialModelPullbackId _) :=
  unitComparison_map_iso (boundedAssemblyReading R T rank d) (boundedReadingAssembly R T rank d)
    bounded_triangle (sheafPolynomialModelPullbackId _)

/-- Reading identifies both directions of the unit isomorphisms. -/
theorem boundedPullbackId_read_iso (R : Type u) [CommRing R] :
    isoWhiskerLeft (boundedReading R T rank d) (boundedPullbackId R T rank d) =
      boundedReadingPullback (T := T) (𝟙 (Spec (.of R))) rank d ≪≫
        isoWhiskerRight (sheafPolynomialModelPullbackId _) (boundedReading R T rank d) :=
  unitComparison_read_iso (boundedFullyFaithful R T rank d) (boundedAssemblyReading R T rank d)
    (boundedReadingAssembly R T rank d) bounded_triangle (sheafPolynomialModelPullbackId _)

/-- Assembly preserves the whole comparison over a pair of coefficient changes. -/
theorem boundedPullbackComp_map_iso (f : Spec (.of S) ⟶ Spec (.of R))
    (g : Spec (.of L) ⟶ Spec (.of S)) :
    isoWhiskerRight (boundedPullbackComp T rank d f g) (boundedAssembly L T rank d) ≪≫
        boundedPullbackAssembly (T := T) (g ≫ f) rank d =
      isoWhiskerLeft (boundedPullback f T rank d) (boundedPullbackAssembly (T := T) g rank d) ≪≫
        isoWhiskerRight (boundedPullbackAssembly (T := T) f rank d)
          (sheafPolynomialModelPullback g) ≪≫
          isoWhiskerLeft (boundedAssembly R T rank d) (sheafPolynomialModelPullbackComp f g) :=
  compositeComparison_map_iso (boundedAssembly R T rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback g) (boundedReadingAssembly S T rank d)
    (boundedReadingAssembly L T rank d) (sheafPolynomialModelPullbackComp f g)

/-- Reading preserves the entire compositor and its inverse. -/
theorem boundedPullbackComp_read_iso (f : Spec (.of S) ⟶ Spec (.of R))
    (g : Spec (.of L) ⟶ Spec (.of S)) :
    isoWhiskerLeft (boundedReading R T rank d) (boundedPullbackComp T rank d f g) ≪≫
        boundedReadingPullback (T := T) (g ≫ f) rank d =
      isoWhiskerRight (boundedReadingPullback (T := T) f rank d) (boundedPullback g T rank d) ≪≫
        isoWhiskerLeft (sheafPolynomialModelPullback f)
          (boundedReadingPullback (T := T) g rank d) ≪≫
          isoWhiskerRight (sheafPolynomialModelPullbackComp f g) (boundedReading L T rank d) :=
  compositeComparison_read_iso (boundedReadingAssembly R T rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback g) (boundedReadingAssembly S T rank d)
    (boundedReading L T rank d) (sheafPolynomialModelPullbackComp f g)

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
