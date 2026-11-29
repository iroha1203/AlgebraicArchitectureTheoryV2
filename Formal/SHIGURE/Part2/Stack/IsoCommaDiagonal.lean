import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence

/-! # The actual iso-comma fiber of a groupoid diagonal

For the diagonal of a groupoid and a discrete family of chosen pairs,
the actual invertible-comparison comma category is equivalent to the
discrete category of isomorphisms between those pairs. This is the
categorical calculation used for the diagonal in Theorem 6.7.

## Implementation notes
The source is the full subcategory of mathlib's original comma category
on invertible comparison arrows, exactly the representation used by
`SHIGURE.StackGeometry.IsoComma`. Only leaf category imports are needed.
The functor reads the two comparison isomorphisms; the inverse uses the
first chosen object, its identity, and the given isomorphism. Unit and
counit are built from these actual comma morphisms.
-/

namespace SHIGURE.StackGeometry

open CategoryTheory

noncomputable section

universe u v w

variable {C : Type u} [Groupoid.{v} C] {I : Type w}

/-- The actual invertible-comparison comma category for a groupoid's
native diagonal and a discrete family of pairs. -/
abbrev DiagonalIsoComma (R : Discrete I ⥤ C × C) :=
  (show ObjectProperty (Comma (Functor.diag C) R) from fun x => IsIso x.hom).FullSubcategory

/-- Read a genuine iso-comma object as its chosen pair and the composite
of the inverse first comparison with the second comparison. -/
def diagonalIsoCommaValue (R : Discrete I ⥤ C × C) (x : DiagonalIsoComma R) :
    Σ i : I, (R.obj ⟨i⟩).1 ≅ (R.obj ⟨i⟩).2 :=
  ⟨x.obj.right.as, (asIso x.obj.hom.1).symm ≪≫ asIso x.obj.hom.2⟩

/-- A genuine comma square preserves the isomorphism read from its two
comparison arrows, including the chosen pair's discrete index. -/
theorem diagonalIsoCommaValue_map (R : Discrete I ⥤ C × C)
    {x y : DiagonalIsoComma R} (f : x ⟶ y) :
    diagonalIsoCommaValue R x = diagonalIsoCommaValue R y := by
  rcases x with ⟨⟨a, ⟨i⟩, p⟩, hp⟩
  rcases y with ⟨⟨b, ⟨j⟩, q⟩, hq⟩
  have hi : i = j := Discrete.eq_of_hom f.hom.right
  subst j
  have hr : f.hom.right = 𝟙 (Discrete.mk i) := Subsingleton.elim _ _
  have h := f.hom.w
  rw [hr, R.map_id, Category.comp_id] at h
  have h₁ : f.hom.left ≫ q.1 = p.1 := congrArg Prod.fst h
  have h₂ : f.hom.left ≫ q.2 = p.2 := congrArg Prod.snd h
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Iso.ext
    change inv p.1 ≫ p.2 = inv q.1 ≫ q.2
    apply (cancel_epi p.1).mp
    calc
      p.1 ≫ (inv p.1 ≫ p.2) = p.2 := by simp
      _ = f.hom.left ≫ q.2 := h₂.symm
      _ = p.1 ≫ (inv q.1 ≫ q.2) := by rw [← h₁]; simp

/-- Actual parallel comma morphisms are equal: the discrete right arrow
and the invertible first comparison uniquely determine their left arrow. -/
instance diagonalIsoComma_hom_subsingleton (R : Discrete I ⥤ C × C)
    (x y : DiagonalIsoComma R) : Subsingleton (x ⟶ y) where
  allEq f g := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · apply (cancel_mono y.obj.hom.1).mp
      have hr : f.hom.right = g.hom.right := Subsingleton.elim _ _
      calc
        f.hom.left ≫ y.obj.hom.1 = (x.obj.hom ≫ R.map f.hom.right).1 :=
          congrArg Prod.fst f.hom.w
        _ = (x.obj.hom ≫ R.map g.hom.right).1 := by rw [hr]
        _ = g.hom.left ≫ y.obj.hom.1 := (congrArg Prod.fst g.hom.w).symm
    · exact Subsingleton.elim _ _

/-- The forward functor acts on actual comma squares by their proved
invariance of the chosen isomorphism. -/
@[simps! obj]
def diagonalIsoCommaFunctor (R : Discrete I ⥤ C × C) :
    DiagonalIsoComma R ⥤ Discrete (Σ i : I, (R.obj ⟨i⟩).1 ≅ (R.obj ⟨i⟩).2) where
  obj x := ⟨diagonalIsoCommaValue R x⟩
  map f := Discrete.eqToHom (diagonalIsoCommaValue_map R f)

/-- A given isomorphism has the canonical comma representative with first
object E, first comparison identity, and second comparison the isomorphism. -/
@[simps! obj_left obj_right obj_hom]
def diagonalIsoCommaCanonical (R : Discrete I ⥤ C × C)
    (z : Σ i : I, (R.obj ⟨i⟩).1 ≅ (R.obj ⟨i⟩).2) : DiagonalIsoComma R :=
  ⟨⟨(R.obj ⟨z.1⟩).1, ⟨z.1⟩, (𝟙 _, z.2.hom)⟩, inferInstance⟩

/-- The inverse functor chooses the canonical actual comma representative. -/
@[simps! obj_obj_left obj_obj_right obj_obj_hom]
def diagonalIsoCommaInverse (R : Discrete I ⥤ C × C) :
    Discrete (Σ i : I, (R.obj ⟨i⟩).1 ≅ (R.obj ⟨i⟩).2) ⥤ DiagonalIsoComma R :=
  Discrete.functor (diagonalIsoCommaCanonical R)

/-- Reading the canonical representative returns the original isomorphism. -/
theorem diagonalIsoCommaValue_canonical (R : Discrete I ⥤ C × C)
    (z : Σ i : I, (R.obj ⟨i⟩).1 ≅ (R.obj ⟨i⟩).2) :
    diagonalIsoCommaValue R (diagonalIsoCommaCanonical R z) = z := by
  rcases z with ⟨i, e⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Iso.ext
    change inv (𝟙 _) ≫ e.hom = e.hom
    simp

/-- The first original comparison is the actual comma isomorphism from
any representative to the canonical one. -/
def diagonalIsoCommaCanonicalIso (R : Discrete I ⥤ C × C) (x : DiagonalIsoComma R) :
    x ≅ diagonalIsoCommaCanonical R (diagonalIsoCommaValue R x) :=
  ObjectProperty.isoMk _ (Comma.isoMk (asIso x.obj.hom.1) (Iso.refl _) (by
    apply Prod.ext
    · change x.obj.hom.1 ≫ 𝟙 _ = (x.obj.hom ≫ R.map (𝟙 _)).1
      rw [R.map_id, Category.comp_id, Category.comp_id]
    · change x.obj.hom.1 ≫ (inv x.obj.hom.1 ≫ x.obj.hom.2) =
        (x.obj.hom ≫ R.map (𝟙 _)).2
      rw [R.map_id, Category.comp_id]
      simp))

/-- The native diagonal's actual iso-comma fiber is the discrete family
of actual isomorphisms, with explicit forward/inverse functors and unit/counit. -/
def diagonalIsoCommaEquivalence (R : Discrete I ⥤ C × C) :
    DiagonalIsoComma R ≌ Discrete (Σ i : I, (R.obj ⟨i⟩).1 ≅ (R.obj ⟨i⟩).2) where
  functor := diagonalIsoCommaFunctor R
  inverse := diagonalIsoCommaInverse R
  unitIso := NatIso.ofComponents (diagonalIsoCommaCanonicalIso R)
    (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun z =>
    eqToIso (congrArg Discrete.mk (diagonalIsoCommaValue_canonical R z.as)))
    (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Full faithfulness follows from the exhibited actual comma unit and
counit; all source and target morphisms remain the original morphisms. -/
def diagonalIsoCommaFunctorFullyFaithful (R : Discrete I ⥤ C × C) :
    (diagonalIsoCommaFunctor R).FullyFaithful :=
  (diagonalIsoCommaEquivalence R).fullyFaithfulFunctor

/-- Every chosen-pair isomorphism has its explicit canonical preimage,
so the forward functor is essentially surjective. -/
instance diagonalIsoCommaFunctor_essSurj (R : Discrete I ⥤ C × C) :
    (diagonalIsoCommaFunctor R).EssSurj where
  mem_essImage z := ⟨diagonalIsoCommaCanonical R z.as,
    ⟨eqToIso (congrArg Discrete.mk (diagonalIsoCommaValue_canonical R z.as))⟩⟩

/-- For a single chosen pair, the actual iso-comma fiber of the diagonal
is exactly the discrete category of isomorphisms between that pair. -/
def diagonalPairIsoCommaEquivalence (E F : C) :
    DiagonalIsoComma (Discrete.functor (fun _ : PUnit => (E, F))) ≌ Discrete (E ≅ F) :=
  (diagonalIsoCommaEquivalence _).trans (Discrete.equivalence
    { toFun := fun z => z.2
      invFun := fun e => ⟨PUnit.unit, e⟩
      left_inv := by rintro ⟨⟨⟩, e⟩; rfl
      right_inv := fun _ => rfl })

/-- The chosen-pair equivalence reads the prescribed actual comparison
isomorphisms on objects, rather than selecting an abstract representative. -/
theorem diagonalPairIsoCommaEquivalence_obj (E F : C)
    (x : DiagonalIsoComma (Discrete.functor (fun _ : PUnit => (E, F)))) :
    (diagonalPairIsoCommaEquivalence E F).functor.obj x =
      Discrete.mk ((asIso x.obj.hom.1).symm ≪≫ asIso x.obj.hom.2) := rfl

end
end SHIGURE.StackGeometry
