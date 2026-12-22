import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelPullbacks
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelBounds
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily

/-! # Typed interpretation and supported declarations over an affine base

## Implementation notes

Use the original interpretation on locally free models, together with its
equalities for affine change and supported restrictions. Between module
presentations the resulting squares are natural isomorphisms. The whole
Part 1 model on each algebra is identified and the exact rank and
translated-term tests determine when the bounded subcategory is preserved.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations Opposite SemanticChanges
  DeclarationContext

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]
  {T V W : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
  [IsEmpty W.signature.Rel] [IsEmpty W.signature.Partial]

/-- All primitive and carrier graphs after pullback along a given interpretation. -/
def interpret (R : Type u) [CommRing R] (i : Interpretation T V) :
    ModelTable R V ⥤ ModelTable R T :=
  transfer (LocallyFreePolynomialModels.interpretationPullbackFunctor i)

/-- The identity interpretation acts through exactly the comparison of the module presentations. -/
def interpretId (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    interpret R (Interpretation.identity T) ≅ 𝟭 _ :=
  transferIso (eqToIso LocallyFreePolynomialModels.interpretationPullbackFunctor_identity) ≪≫
    transferId R T

/-- The composite comparison follows the original contravariant order. -/
def interpretComp (R : Type u) [CommRing R] (j : Interpretation V W) (i : Interpretation T V) :
    interpret R j ⋙ interpret R i ≅ interpret R (j.comp i) :=
  transferComp (LocallyFreePolynomialModels.interpretationPullbackFunctor j)
    (LocallyFreePolynomialModels.interpretationPullbackFunctor i) ≪≫
      transferIso (eqToIso (LocallyFreePolynomialModels.interpretationPullbackFunctor_comp j i).symm)

/-- Arbitrary coefficient maps commute with the entire pullback along the actual interpretation. -/
def interpretChange (f : Spec (.of S) ⟶ Spec (.of R)) (i : Interpretation T V) :
    interpret R i ⋙ pullback T f ≅ pullback V f ⋙ interpret S i :=
  transferComp (LocallyFreePolynomialModels.interpretationPullbackFunctor i)
    (LocallyFreePolynomialModels.pullbackFunctor f) ≪≫
      transferIso (eqToIso (LocallyFreePolynomialModels.interpretation_coefficient_square f i)) ≪≫
      (transferComp (LocallyFreePolynomialModels.pullbackFunctor f)
        (LocallyFreePolynomialModels.interpretationPullbackFunctor i)).symm

section Evaluation

variable {C D E K L M : Type*} [Category C] [Category D] [Category E] [Category K]
  [Category L] [Category M]

/-- Compare evaluations by first using the presentation square and then the semantic square. -/
private def evaluationSquare {a : L ⥤ C} {b : M ⥤ D}
    {f : C ⥤ D} {g : L ⥤ M} (e : g ⋙ b ≅ a ⋙ f)
    {x : L ⥤ E} {y : M ⥤ K} {u : C ⥤ E} {v : D ⥤ K}
    (p : x ≅ a ⋙ u) (q : y ≅ b ⋙ v) (k : E ⥤ K)
    (h : f ⋙ v = u ⋙ k) : g ⋙ y ≅ x ⋙ k :=
  Functor.isoWhiskerLeft g q ≪≫ Functor.isoWhiskerRight e v ≪≫
    Functor.isoWhiskerLeft a (eqToIso h) ≪≫ Functor.isoWhiskerRight p.symm k

end Evaluation

/-- Part 1 evaluation on the specified algebra preserves all terms and all comparison maps. -/
def interpretTest (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (i : Interpretation T V) :
    interpret R i ⋙ testFunctor S T ≅ testFunctor (R := R) S V ⋙ i.pullback :=
  evaluationSquare (transferAssembly (LocallyFreePolynomialModels.interpretationPullbackFunctor i))
    (testFunctorIso (R := R) S V) (testFunctorIso (R := R) S T) i.pullback
    (LocallyFreePolynomialModels.interpretationPullbackFunctor_evaluate i _ (affine R S))

/-- The exact carrier and degree conditions for an interpreted object to lie in a bounded fiber. -/
theorem interpret_bounds_iff (i : Interpretation T V) (A : ModelTable R V)
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    bounds R T rank d ((interpret R i).obj A) ↔
      A.data.rank ∘ i.onSort = rank ∧ SheafTranslationDegreeAt i A.assemble d := by
  exact (bounds_read_iff R T rank d (A.assemble.interpretationPullback i)).trans
    (and_congr_right fun _ =>
      LocallyFreePolynomialModels.interpretationPullback_hasDegreeBounds_iff i A.assemble d)

/-- Arbitrary affine scalar change preserves the original ranks and every degree cap. -/
theorem pullback_bounds (f : Spec (.of S) ⟶ Spec (.of R)) (A : ModelTable R T)
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (h : bounds R T rank d A) :
    bounds S T rank d ((pullback T f).obj A) := by
  obtain ⟨r, b⟩ := (bounds_iff R T rank d A).mp h
  exact (bounds_read_iff S T rank d (A.assemble.pullback f)).mpr
    ⟨r, SheafPolynomialStructure.HasDegreeBounds.pullback f
      (fun s => (A.data.assemble_rank s).1) d b⟩

/-- Transfer the actual Part 3 pullback between each pair of fixed-rank categories. -/
def boundedPullback (f : Spec (.of S) ⟶ Spec (.of R)) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    Bounded R T rank d ⥤ Bounded S T rank d :=
  boundedAssembly R T rank d ⋙ sheafPolynomialModelPullback f ⋙ boundedReading S T rank d

/-- A general interpretation respecting the translated degree caps acts on all bounded
local objects and comparisons, with the original rank profile restricted along the sorts. -/
def boundedInterpret (R : Type u) [CommRing R] (i : Interpretation T V)
    (rank : V.signature.SortType → ℕ) (dV : SheafPolynomialDegreeBounds V.signature)
    (dT : SheafPolynomialDegreeBounds T.signature)
    (h : ∀ A : Bounded R V rank dV, SheafTranslationDegreeAt i A.obj.assemble dT) :
    Bounded R V rank dV ⥤ Bounded R T (rank ∘ i.onSort) dT :=
  (bounds R T (rank ∘ i.onSort) dT).lift ((bounds R V rank dV).ι ⋙ interpret R i)
    fun A => (interpret_bounds_iff i A.obj _ dT).mpr
      ⟨congrArg (fun r => r ∘ i.onSort) A.property.1, h A⟩

section Declarations

/-- The Part 3 context interpretation acts by the Part 1 named
restriction on every ordinary model and every comparison. -/
private theorem contextPullback_eq {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
    (h : U ≤ V) :
    (SetTheory.contextInterpretation h).pullback = Selected.modelRestriction h := by
  rw [← Copying.restrictNativePresentation_eq h]
  have objects (A : Model (Selected.theory V)) :
      (SetTheory.contextInterpretation h).pullback.obj A =
        (Copying.restrictNativePresentation h).obj A := by
    apply ObjectProperty.FullSubcategory.ext
    exact ContextFamilies.contextInterpretation_native h A
  refine CategoryTheory.Functor.ext objects ?_
  intro A B H
  apply Model.hom_ext
  intro s x
  simp only [Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply]
  rfl

variable {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {U V W : DeclarationContext P}

/-- Every supported declaration inclusion gives the corresponding coefficientwise restriction. -/
def restriction (R : Type u) [CommRing R] (h : U ≤ V) :
    ModelTable R (Selected.theory V) ⥤ ModelTable R (Selected.theory U) :=
  transfer (SheafContextFamilies.contextRestrictionFunctor h)

/-- The restriction square at an arbitrary algebra is natural in all
linear comparisons and uses the literal Part 1 declaration functor. -/
def restrictionTests (S : Type u) [CommRing S] [Algebra R S] (h : U ≤ V) :
    restriction R h ⋙ testFunctor (R := R) S (Selected.theory U) ≅
      testFunctor (R := R) S (Selected.theory V) ⋙ Selected.modelRestriction h :=
  interpretTest R S (SetTheory.contextInterpretation h) ≪≫
    Functor.isoWhiskerLeft (testFunctor (R := R) S (Selected.theory V))
      (eqToIso (contextPullback_eq h))

/-- The original selected model acts on each algebra, with all names and all Laws. -/
def restrictionTest (S : Type u) [CommRing S] [Algebra R S] (h : U ≤ V)
    (A : ModelTable R (Selected.theory V)) :
    ((restriction R h).obj A).evaluate S ≅ (Selected.modelRestriction h).obj (A.evaluate S) :=
  (restrictionTests (R := R) S h).app A

/-- No declaration is removed by the identity inclusion. -/
def restrictionId (R : Type u) [CommRing R] (U : DeclarationContext P) :
    restriction R (le_refl U) ≅ 𝟭 _ := by
  have e : SheafContextFamilies.contextRestrictionFunctor (X := Spec (.of R)) (le_refl U) =
      𝟭 _ := congrArg (fun a => a.toFunctor)
        ((SheafContextFamilies.contextModels P (Spec (.of R))).map_id (op U))
  exact transferIso (eqToIso e) ≪≫ transferId R _

/-- Successive restrictions recover the same original declaration as direct restriction. -/
def restrictionComp (R : Type u) [CommRing R] (h : U ≤ V) (k : V ≤ W) :
    restriction R k ⋙ restriction R h ≅ restriction R (h.trans k) := by
  have e : SheafContextFamilies.contextRestrictionFunctor (X := Spec (.of R)) k ⋙
      SheafContextFamilies.contextRestrictionFunctor h =
        SheafContextFamilies.contextRestrictionFunctor (h.trans k) :=
    congrArg (fun a => a.toFunctor) ((SheafContextFamilies.contextModels P (Spec (.of R))).map_comp
      (homOfLE k).op (homOfLE h).op).symm
  exact transferComp _ _ ≪≫ transferIso (eqToIso e)

/-- Arbitrary affine coefficient changes commute with all supported declaration restrictions. -/
def restrictionChange (h : U ≤ V) (f : Spec (.of S) ⟶ Spec (.of R)) :
    restriction R h ⋙ pullback (Selected.theory U) f ≅
      pullback (Selected.theory V) f ⋙ restriction S h :=
  interpretChange f (SetTheory.contextInterpretation h)

/-- The supported interpretation square on arbitrary smaller and larger contexts. -/
def supportedSquare (R : Type u) [CommRing R] {I : Interpretation P.theory Q.theory}
    {U' V' : DeclarationContext Q}
    (small : SetTheory.RepresentativeSupported I U U')
    (large : SetTheory.RepresentativeSupported I V V') (h : U ≤ V) (k : U' ≤ V') :
    interpret R large.restrictedInterpretation ⋙ restriction R h ≅
      restriction R k ⋙ interpret R small.restrictedInterpretation :=
  transferComp _ _ ≪≫ transferIso (eqToIso (SheafContextFamilies.supported_context_square
    (X := Spec (.of R)) small large h k)) ≪≫ (transferComp _ _).symm

end Declarations

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
