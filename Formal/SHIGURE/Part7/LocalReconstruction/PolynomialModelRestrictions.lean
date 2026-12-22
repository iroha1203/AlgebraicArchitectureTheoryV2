import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialRestrictions
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextRestriction

/-! # Supported declaration restrictions for the free model equivalence

## Implementation notes

The declaration contexts of Part 1 enforce the original support
conditions. On objects we use the actual Part 3 reduct, and its action on
arrows is proved from the named Part 1 model maps on each test algebra.
The free ranks, point values, inherited degree bounds and comparisons
are retained. The two inverse functor equations then compare the local
and Part 3 restrictions on all objects and arrows.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial.ModelTable

open CategoryTheory DeclarationContext PolynomialRealizations

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {U V W : DeclarationContext P}

/-- The Part 3 reduct of a model and its literal restricted ranks. -/
def nativeReduct (h : U ≤ V) (A : NaturalModels R (Selected.theory V)) :
    NaturalModels R (Selected.theory U) :=
  ⟨A.1 ∘ (Selected.namesOfLE h).onSort, A.2.contextRestrict h⟩

/-- The Part 3 reduct evaluated at each test is the original named Part 1 restriction. -/
theorem nativeReduct_evaluate (h : U ≤ V) (A : NaturalModels R (Selected.theory V))
    (K : Type u) [CommRing K] [Algebra R K] :
    (nativeReduct h A).2.evaluate K =
      (Copying.restrictNativePresentation h).obj (A.2.evaluate K) := by
  rw [Copying.restrictNativePresentation_eq]
  exact A.2.contextRestrict_evaluate h K

/-- Every natural linear comparison restricts to the retained sorts and equations. -/
def nativeReductMap (h : U ≤ V) {A B : NaturalModels R (Selected.theory V)} (f : A ⟶ B) :
    nativeReduct h A ⟶ nativeReduct h B :=
  NaturalModels.homOfNative (fun s => f.val ((Selected.namesOfLE h).onSort s))
    (fun K _ _ => eqToHom (nativeReduct_evaluate h A K) ≫
      (Copying.restrictNativePresentation h).map (f.realModelHom K) ≫
      eqToHom (nativeReduct_evaluate h B K).symm) (fun K _ _ s x => by
        simp only [Model.comp_apply, Model.eqToHom_apply]
        exact f.realModelHom_apply K _ _)

/-- The supported Part 3 model restriction is a functor on the entire comparison category. -/
def nativeRestriction (R : Type u) [CommRing R] (h : U ≤ V) :
    NaturalModels R (Selected.theory V) ⥤ NaturalModels R (Selected.theory U) where
  obj := nativeReduct h
  map := nativeReductMap h
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- Restricted families are selected by the original sort map, before
evaluating at a test algebra or choosing a basis. -/
theorem nativeRestriction_val (h : U ≤ V) {A B : NaturalModels R (Selected.theory V)}
    (f : A ⟶ B) :
    ((nativeRestriction R h).map f).val = fun s => f.val ((Selected.namesOfLE h).onSort s) :=
  rfl

/-- With equal endpoint models, equality of the underlying linear families
suffices for equality of arrows after the prescribed transports. -/
private theorem conjugate_linear {T : Theory.{u}} [IsEmpty T.signature.Rel]
    [IsEmpty T.signature.Partial] {A B C D : NaturalModels R T}
    (p : A = C) (q : B = D) (f : A ⟶ B) (g : C ⟶ D) (same : HEq f.val g.val) :
    f = eqToHom p ≫ g ≫ eqToHom q.symm := by
  subst C D
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Subtype.ext (eq_of_heq same)

/-- Identity support keeps the entire natural model and all arrow components. -/
theorem nativeRestriction_id (R : Type u) [CommRing R] (U : DeclarationContext P) :
    nativeRestriction R (le_refl U) = 𝟭 (NaturalModels R (Selected.theory U)) := by
  have e (A : NaturalModels R (Selected.theory U)) : nativeReduct (le_refl U) A = A :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext A.2.val.restrict_identity))
  exact CategoryTheory.Functor.ext e fun A B f =>
    conjugate_linear (e A) (e B) ((nativeRestriction R (le_refl U)).map f) f HEq.rfl

/-- Composing two supported restrictions keeps the literal composite ranks and arrows. -/
theorem nativeRestriction_comp (R : Type u) [CommRing R] (h : U ≤ V) (k : V ≤ W) :
    nativeRestriction R k ⋙ nativeRestriction R h = nativeRestriction R (h.trans k) := by
  have e (A : NaturalModels R (Selected.theory W)) :
      nativeReduct h (nativeReduct k A) = nativeReduct (h.trans k) A :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext
      (A.2.val.restrict_comp (Selected.namesOfLE h) (Selected.namesOfLE k))))
  refine CategoryTheory.Functor.ext e fun A B f =>
    conjugate_linear (e A) (e B) ((nativeRestriction R k ⋙ nativeRestriction R h).map f)
      ((nativeRestriction R (h.trans k)).map f) ?_
  simp only [Functor.comp_map, nativeRestriction_val]
  exact HEq.rfl

/-- The support square in Part 3 commutes with every coefficient change. -/
theorem nativeRestriction_coefficients (φ : R →+* S) (h : U ≤ V) :
    nativeRestriction R h ⋙ NaturalModels.coefficientChange (Selected.theory U) φ =
      NaturalModels.coefficientChange (Selected.theory V) φ ⋙ nativeRestriction S h := by
  refine CategoryTheory.Functor.ext
    (fun A => Sigma.ext rfl (heq_of_eq (A.2.contextRestrict_baseChange h φ))) ?_
  intro A B f
  apply NaturalModels.hom_ext
  intro K _ _ s x
  simp only [NaturalModels.comp_apply, NaturalModels.eqToHom_apply]
  rfl

/-- Restrict the original finite observations to a support-closed subcontext. -/
def restriction (R : Type u) [CommRing R] (h : U ≤ V) :
    ModelTable R (Selected.theory V) ⥤ ModelTable R (Selected.theory U) :=
  assembly R _ ⋙ nativeRestriction R h ⋙ reading R _

/-- The local object map uses precisely the retained primitive names and ranks. -/
theorem restriction_data (h : U ≤ V) (X : ModelTable R (Selected.theory V)) :
    ((restriction R h).obj X).data = X.data.restrict (Selected.namesOfLE h) := rfl

/-- Every retained primitive inherits its own high-coefficient condition. -/
theorem restriction_bounded (h : U ≤ V) {X : ModelTable R (Selected.theory V)}
    {d : PrimitiveDegreeBounds (Selected.signature V)} (hd : X.data.Bounded d) :
    ((restriction R h).obj X).data.Bounded (d.restrict (Selected.namesOfLE h)) :=
  hd.restrict _

/-- Restriction at retained sorts is the identity on the original comparison values. -/
theorem restriction_map_apply (h : U ≤ V) {X Y : ModelTable R (Selected.theory V)}
    (f : X ⟶ Y) (K : Type u) [CommRing K] [Algebra R K] (s : (Selected.signature U).SortType)
    (x : Fin (X.rank ((Selected.namesOfLE h).onSort s)) → K) :
    Hom.app ((restriction R h).map f) K s x =
      Hom.app f K ((Selected.namesOfLE h).onSort s) x :=
  readHom_apply (nativeReductMap h (Hom.assemble f)) K s x

/-- Theorem 22.2a(3). Assembly commutes with declaration restriction on all Hom sets. -/
theorem restriction_assembly (R : Type u) [CommRing R] (h : U ≤ V) :
    restriction R h ⋙ assembly R (Selected.theory U) =
      assembly R (Selected.theory V) ⋙ nativeRestriction R h := by
  rw [restriction, Functor.assoc, Functor.assoc, reading_assembly, Functor.comp_id]

/-- Theorem 22.2a(3). Reading and supported restriction likewise commute. -/
theorem reading_restriction (R : Type u) [CommRing R] (h : U ≤ V) :
    reading R (Selected.theory V) ⋙ restriction R h =
      nativeRestriction R h ⋙ reading R (Selected.theory U) := by
  rw [restriction, ← Functor.assoc, reading_assembly, Functor.id_comp]

/-- Identity support keeps all local observations. -/
theorem restriction_id (R : Type u) [CommRing R] (U : DeclarationContext P) :
    restriction R (le_refl U) = 𝟭 (ModelTable R (Selected.theory U)) := by
  rw [restriction, nativeRestriction_id, Functor.id_comp, assembly_reading]

/-- Composition of supported selections commutes with the local reconstruction. -/
theorem restriction_comp (R : Type u) [CommRing R] (h : U ≤ V) (k : V ≤ W) :
    restriction R k ⋙ restriction R h = restriction R (h.trans k) := by
  change (restriction R k ⋙ assembly R (Selected.theory V)) ⋙
      nativeRestriction R h ⋙ reading R (Selected.theory U) = _
  rw [restriction_assembly, Functor.assoc, ← Functor.assoc (nativeRestriction R k),
    nativeRestriction_comp]
  rfl

/-- Every coefficient map commutes with every supported local selection. -/
theorem restriction_coefficients (φ : R →+* S) (h : U ≤ V) :
    restriction R h ⋙ coefficients (Selected.theory U) φ =
      coefficients (Selected.theory V) φ ⋙ restriction S h := by
  change (restriction R h ⋙ assembly R (Selected.theory U)) ⋙
      NaturalModels.coefficientChange _ φ ⋙ reading S (Selected.theory U) =
    (coefficients (Selected.theory V) φ ⋙ assembly S (Selected.theory V)) ⋙
      nativeRestriction S h ⋙ reading S (Selected.theory U)
  rw [restriction_assembly, coefficients_assembly, Functor.assoc, Functor.assoc,
    ← Functor.assoc (nativeRestriction R h), nativeRestriction_coefficients, Functor.assoc]

section Bounded

variable (h : U ≤ V)
  (c : ((Selected.signature V).SortType → ℕ) → Prop)
  (b : ((Selected.signature U).SortType → ℕ) → Prop)
  (d : PrimitiveDegreeBounds (Selected.signature V))
  (retained : ∀ r, c r → b (r ∘ (Selected.namesOfLE h).onSort))

/-- Restrict all local comparisons when the original carrier condition implies
the retained carrier condition. Every primitive keeps its own degree. -/
def boundedRestriction (R : Type u) [CommRing R] :
    (tableCondition R (Selected.theory V) c d).FullSubcategory ⥤
      (tableCondition R (Selected.theory U) b (d.restrict (Selected.namesOfLE h))).FullSubcategory :=
  (tableCondition R _ _ _).lift
    ((tableCondition R (Selected.theory V) c d).ι ⋙ restriction R h) fun X =>
      ⟨retained X.obj.rank X.property.1, restriction_bounded h X.property.2⟩

/-- The restriction in Part 3 on the same two constrained model categories. -/
def boundedNativeRestriction (R : Type u) [CommRing R] :
    (nativeCondition R (Selected.theory V) c d).FullSubcategory ⥤
      (nativeCondition R (Selected.theory U) b (d.restrict (Selected.namesOfLE h))).FullSubcategory :=
  (nativeCondition R _ _ _).lift
    ((nativeCondition R (Selected.theory V) c d).ι ⋙ nativeRestriction R h) fun A =>
      ⟨retained A.obj.1 A.property.1,
        NaturalStructure.HasDegreeBounds.restrict A.property.2 (Selected.namesOfLE h)⟩

/-- Assembly is compatible with the support restriction on both constrained categories. -/
theorem boundedRestriction_assembly (R : Type u) [CommRing R] :
    boundedRestriction h c b d retained R ⋙
        boundedAssembly R (Selected.theory U) b (d.restrict (Selected.namesOfLE h)) =
      boundedAssembly R (Selected.theory V) c d ⋙ boundedNativeRestriction h c b d retained R := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (tableCondition R (Selected.theory V) c d).ι ⋙ F)
    (restriction_assembly R h)

/-- Reading is compatible with the restriction preserving support, ranks and degrees. -/
theorem boundedReading_restriction (R : Type u) [CommRing R] :
    boundedReading R (Selected.theory V) c d ⋙ boundedRestriction h c b d retained R =
      boundedNativeRestriction h c b d retained R ⋙
        boundedReading R (Selected.theory U) b (d.restrict (Selected.namesOfLE h)) := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (nativeCondition R (Selected.theory V) c d).ι ⋙ F)
    (reading_restriction R h)

end Bounded

end

end SHIGURE.Reconstruction.Polynomial.ModelTable
