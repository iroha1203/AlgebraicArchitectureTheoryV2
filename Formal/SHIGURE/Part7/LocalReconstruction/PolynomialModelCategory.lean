import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialModelMaps

/-! # Reading and assembling the actual category of free polynomial models

## Implementation notes

The rank family is retained literally on both sides of Theorem 22.2a(3).
The two functor equations use only the induced rank casts for equal models.
These casts are identities on the original carriers of finite rank. Thus every
component of every arrow is recovered without choosing representatives up
to isomorphism or requiring the state map to be invertible.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial.ModelTable

open CategoryTheory PolynomialRealizations

noncomputable section

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Read every natural comparison as its complete local graph family. -/
def readHom {A B : NaturalModels R T} (f : A ⟶ B) : read A ⟶ read B :=
  Hom.read (eqToHom (assemble_read A) ≫ f ≫ eqToHom (assemble_read B).symm)

/-- Every sort of a read arrow has its original value on every test algebra. -/
theorem readHom_apply {A B : NaturalModels R T} (f : A ⟶ B) (S : Type u)
    [CommRing S] [Algebra R S] (s : T.signature.SortType) (x : Fin (A.1 s) → S) :
    Hom.app (readHom f) S s x = f.val.app S s x := by
  rw [readHom, Hom.app_read, NaturalModels.comp_apply, NaturalModels.comp_apply,
    NaturalModels.eqToHom_apply, NaturalModels.eqToHom_apply]
  rfl

/-- The local identity morphism uses the identity graph on every test. -/
theorem id_apply (X : ModelTable R T) (S : Type u) [CommRing S] [Algebra R S]
    (s : T.signature.SortType) (x : Fin (X.rank s) → S) :
    Hom.app (𝟙 X) S s x = x :=
  Hom.app_identity S s x

/-- All local morphisms compose by the relational formula (22.1). -/
theorem comp_apply {X Y Z : ModelTable R T} (f : X ⟶ Y) (g : Y ⟶ Z)
    (S : Type u) [CommRing S] [Algebra R S] (s : T.signature.SortType) (x : Fin (X.rank s) → S) :
    Hom.app (f ≫ g) S s x = Hom.app g S s (Hom.app f S s x) :=
  Hom.app_comp f g S s x

/-- Equality of local models induces precisely the corresponding rank cast. -/
theorem eqToHom_apply {X Y : ModelTable R T} (h : X = Y)
    (S : Type u) [CommRing S] [Algebra R S] (s : T.signature.SortType) (x : Fin (X.rank s) → S) :
    Hom.app (eqToHom h) S s x =
      cast (congrArg (fun Z : ModelTable R T => Fin (Z.rank s) → S) h) x := by
  cases h
  exact id_apply X S s x

/-- The free polynomial reading functor of Theorem 22.2a(3). -/
def reading (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    NaturalModels R T ⥤ ModelTable R T where
  obj := read
  map f := readHom f
  map_id A := by
    apply Hom.ext_app
    intro S s x
    rw [readHom_apply, NaturalModels.id_apply, id_apply]
  map_comp f g := by
    apply Hom.ext_app
    intro S s x
    rw [readHom_apply, NaturalModels.comp_apply, comp_apply, readHom_apply, readHom_apply]

variable (R T)

/-- The Part 3 round trip recovers all models and primitive-preserving linear maps. -/
theorem reading_assembly :
    reading R T ⋙ assembly R T = 𝟭 (NaturalModels R T) := by
  refine CategoryTheory.Functor.ext assemble_read ?_
  intro A B f
  exact Hom.assemble_read (eqToHom (assemble_read A) ≫ f ≫ eqToHom (assemble_read B).symm)

/-- The local round trip recovers all primitive, quantity and state comparison tables. -/
theorem assembly_reading :
    assembly R T ⋙ reading R T = 𝟭 (ModelTable R T) := by
  refine CategoryTheory.Functor.ext read_assemble ?_
  intro X Y f
  apply Hom.ext_app
  intro S s x
  change Hom.app (readHom (Hom.assemble f)) S s x =
    Hom.app (eqToHom (read_assemble X) ≫ f ≫ eqToHom (read_assemble Y).symm) S s x
  rw [readHom_apply, comp_apply, comp_apply, eqToHom_apply, eqToHom_apply]
  rfl

/-- Theorem 22.2a(3) for arbitrary finite-free ranks and the full Part 3
category of natural polynomial models with linear comparisons. -/
def equivalence : NaturalModels R T ≌ ModelTable R T :=
  CategoryTheory.Equivalence.mk (reading R T) (assembly R T)
    (eqToIso (reading_assembly R T).symm) (eqToIso (assembly_reading R T))

/-- At each fixed test, the equivalence recovers the entire Part 1 model
and all linear model arrows via the original evaluator. -/
theorem evaluation (S : Type u) [CommRing S] [Algebra R S] :
    reading R T ⋙ assembly R T ⋙ NaturalModels.evaluate S = NaturalModels.evaluate S := by
  rw [← Functor.assoc, reading_assembly, Functor.id_comp]

end

end SHIGURE.Reconstruction.Polynomial.ModelTable
