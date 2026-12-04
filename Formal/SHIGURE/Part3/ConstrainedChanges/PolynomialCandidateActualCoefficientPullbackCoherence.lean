import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoefficientPullback

/-! # Coherence of coefficient restriction at the original Part I pullback

The comparison is natural in all arrows of the original rule quotient. Its
unit and composition diagrams compare the actual transported rule words,
including their images under the genuine pullback of the original word.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R S U T : Type u}
variable [CommRing k] [CommRing R] [CommRing S] [CommRing U] [CommRing T]
variable {L : WithAuthoredCharts V k}
variable (I : L.Interpreted) (c : k →+* R)

private abbrev restrictTest (f : R →+* S) (a : Algebra S T) : Algebra R T :=
  ((@algebraMap S T _ _ a).comp f).toAlgebra

private abbrev Rules (c : k →+* R) :=
  SyntaxGroupoid (PolynomialRules.presentation L.presentation c)

private def vertexReadout (c : k →+* R) (a : Algebra R T) (v : Fin V.vertexCount) :
    SemanticObject L.presentation c ⥤ SHIGURE.Model (L.base.partILocalTheory v) where
  obj A := by
    letI : Algebra R T := a
    exact ModelAt (L := L) c A v T
  map {A B} m := by
    letI : Algebra R T := a
    exact (vertexModelIso (L := L) c (A := A) (B := B) m v T).hom
  map_id A := by
    letI : Algebra R T := a
    apply ObjectProperty.hom_ext
    apply StructureMap.ext
    intro s x
    cases s <;> rfl
  map_comp m n := by
    letI : Algebra R T := a
    apply ObjectProperty.hom_ext
    apply StructureMap.ext
    intro s x
    cases s <;> rfl

private def wordReadout (a : Algebra R T) {s t : Fin V.vertexCount} (p : V.Word s t) :
    SemanticObject L.presentation c ⥤ SHIGURE.Model (L.base.partILocalTheory s) :=
  vertexReadout c a t ⋙ (I.wordInterpretation p).pullback

/-- Read the genuine pullback model of the endpoint of the given word
as a functor of each rule and every comparison in the rule quotient. -/
def actualWordReadout (a : Algebra R T) {s t : Fin V.vertexCount} (p : V.Word s t) :
    Rules (L := L) c ⥤ SHIGURE.Model (L.base.partILocalTheory s) :=
  PolynomialRules.actualEvaluation L.presentation c ⋙ I.wordReadout c a p

private theorem transport_onSort {Q : Theory} {A B : SHIGURE.Model Q}
    (h : A = B) (s : Q.signature.SortType) :
    HEq ((eqToHom h : A ⟶ B).hom.onSort s) (id : A.obj.carrier s → A.obj.carrier s) := by
  cases h
  rfl

/-- The coefficient comparison is natural in every original rule comparison
and lies in the model category of the real start vertex of the word. -/
def actualWordChi (f : R →+* S) (a : Algebra S T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    PolynomialRules.changeWords L.presentation c f ⋙ I.actualWordReadout (f.comp c) a p ≅
      I.actualWordReadout c (restrictTest f a) p := by
  letI : Algebra S T := a
  refine NatIso.ofComponents (fun x => I.actualWordPullbackCoefficientIso c f (T := T) x p) ?_
  intro x y m
  apply ObjectProperty.hom_ext
  apply StructureMap.ext
  intro q w
  let F := PolynomialRules.changeWords L.presentation c f
  let J := (I.wordInterpretation p).pullback
  let hx := actualModelAt_coefficientChange (T := T) c f x t
  let hy := actualModelAt_coefficientChange (T := T) c f y t
  have tx := eq_of_heq (transport_onSort (congrArg J.obj hx) q)
  have ty := eq_of_heq (transport_onSort (congrArg J.obj hy) q)
  change (J.map (eqToHom hy)).hom.onSort q
      (((I.actualWordReadout (f.comp c) a p).map (F.map m)).hom.onSort q w) =
    ((I.actualWordReadout c (restrictTest f a) p).map m).hom.onSort q
      ((J.map (eqToHom hx)).hom.onSort q w)
  simpa only [eqToHom_map, tx, ty, id_eq] using
    congrFun (congrFun (I.actualComparison_pullback_coefficientChange (T := T) c f m p) q) w

/-- This identifies the components of the natural comparison with the
comparison whose primitive state square is proved for the actual word. -/
theorem actualWordChi_app (f : R →+* S) (a : Algebra S T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (L := L) c) :
    (I.actualWordChi c f a p).app x =
      (letI : Algebra S T := a
       I.actualWordPullbackCoefficientIso c f x p) := rfl

private theorem chi_transport (f : R →+* S) (a : Algebra S T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (L := L) c) :
    ∃ h, (I.actualWordChi c f a p).hom.app x = eqToHom h := by
  letI : Algebra S T := a
  change ∃ h, (I.wordInterpretation p).pullback.map
    (eqToHom (actualModelAt_coefficientChange (T := T) c f x t)) = eqToHom h
  rw [eqToHom_map]
  exact ⟨_, rfl⟩

private theorem wordReadout_unit_transport (a : Algebra R T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (L := L) c) :
    ∃ h, (I.actualWordReadout c a p).map
      ((PolynomialRules.changeWordsUnit L.presentation c).hom.app x) = eqToHom h := by
  obtain ⟨h, hh⟩ := PolynomialRules.eval_unit_transport L.presentation c x
  refine ⟨congrArg (I.wordReadout c a p).obj h, ?_⟩
  change (I.wordReadout c a p).map
    ((PolynomialRules.actualEvaluation L.presentation c).map _) = _
  rw [hh, eqToHom_map]

private theorem wordReadout_comp_transport (f : R →+* S) (g : S →+* U) (a : Algebra U T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (L := L) c) :
    ∃ h, (I.actualWordReadout ((g.comp f).comp c) a p).map
      ((PolynomialRules.changeWordsComp L.presentation c f g).hom.app x) = eqToHom h := by
  obtain ⟨h, hh⟩ := PolynomialRules.eval_comp_transport L.presentation c f g x
  let F := I.wordReadout ((g.comp f).comp c) a p
  refine ⟨congrArg F.obj h, ?_⟩
  change F.map ((PolynomialRules.actualEvaluation L.presentation ((g.comp f).comp c)).map _) = _
  rw [hh, eqToHom_map]

private theorem restrictTest_id (a : Algebra R T) : restrictTest (RingHom.id R) a = a := by
  letI : Algebra R T := a
  change ((algebraMap R T).comp (RingHom.id R)).toAlgebra = a
  rw [RingHom.comp_id, toAlgebra_algebraMap]

/-- Identity compatibility of the pullback comparison, as an equality of
natural transformations on every arrow of the original rule quotient. -/
theorem actualWordChi_unit (a : Algebra R T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    (I.actualWordChi c (RingHom.id R) a p).hom ≫
        (eqToIso (congrArg (fun b => I.actualWordReadout c b p) (restrictTest_id a))).hom =
      (Functor.isoWhiskerRight (PolynomialRules.changeWordsUnit L.presentation c)
        (I.actualWordReadout c a p)).hom := by
  apply NatTrans.ext
  funext x
  obtain ⟨_, h₁⟩ := I.chi_transport c (RingHom.id R) a p x
  obtain ⟨_, h₂⟩ := I.wordReadout_unit_transport c a p x
  change (I.actualWordChi c (RingHom.id R) a p).hom.app x ≫
      (eqToHom (congrArg (fun b => I.actualWordReadout c b p) (restrictTest_id a))).app x =
      (I.actualWordReadout c a p).map
        ((PolynomialRules.changeWordsUnit L.presentation c).hom.app x)
  simp only [h₁, h₂, eqToHom_app, eqToHom_trans]

/-- The two-stage comparison equals the comparison for the composite
after applying the actual rule composition comparison in the pullback. -/
theorem actualWordChi_comp (f : R →+* S) (g : S →+* U) (a : Algebra U T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    (Functor.isoWhiskerLeft (PolynomialRules.changeWords L.presentation c f)
        (I.actualWordChi (f.comp c) g a p)).hom ≫
        (I.actualWordChi c f (restrictTest g a) p).hom =
      (Functor.isoWhiskerRight (PolynomialRules.changeWordsComp L.presentation c f g)
        (I.actualWordReadout ((g.comp f).comp c) a p)).hom ≫
        (I.actualWordChi c (g.comp f) a p).hom := by
  apply NatTrans.ext
  funext x
  obtain ⟨_, h₁⟩ := I.chi_transport (f.comp c) g a p
    ((PolynomialRules.changeWords L.presentation c f).obj x)
  obtain ⟨_, h₂⟩ := I.chi_transport c f (restrictTest g a) p x
  obtain ⟨_, h₃⟩ := I.wordReadout_comp_transport c f g a p x
  obtain ⟨_, h₄⟩ := I.chi_transport c (g.comp f) a p x
  change (I.actualWordChi (f.comp c) g a p).hom.app
      ((PolynomialRules.changeWords L.presentation c f).obj x) ≫
      (I.actualWordChi c f (restrictTest g a) p).hom.app x =
    (I.actualWordReadout ((g.comp f).comp c) a p).map
      ((PolynomialRules.changeWordsComp L.presentation c f g).hom.app x) ≫
      (I.actualWordChi c (g.comp f) a p).hom.app x
  simp only [h₁, h₂, h₃, h₄, eqToHom_trans]

/-- The unit equality is an equality of natural isomorphisms and therefore
identifies their inverse transformations as well. -/
theorem actualWordChi_unit_iso (a : Algebra R T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    I.actualWordChi c (RingHom.id R) a p ≪≫
        eqToIso (congrArg (fun b => I.actualWordReadout c b p) (restrictTest_id a)) =
      Functor.isoWhiskerRight (PolynomialRules.changeWordsUnit L.presentation c)
        (I.actualWordReadout c a p) := by
  apply Iso.ext
  exact I.actualWordChi_unit c a p

/-- The composite equality identifies the forward and inverse comparisons
on the actual pullback model functors. -/
theorem actualWordChi_comp_iso (f : R →+* S) (g : S →+* U) (a : Algebra U T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    Functor.isoWhiskerLeft (PolynomialRules.changeWords L.presentation c f)
        (I.actualWordChi (f.comp c) g a p) ≪≫
        I.actualWordChi c f (restrictTest g a) p =
      Functor.isoWhiskerRight (PolynomialRules.changeWordsComp L.presentation c f g)
        (I.actualWordReadout ((g.comp f).comp c) a p) ≪≫
        I.actualWordChi c (g.comp f) a p := by
  apply Iso.ext
  exact I.actualWordChi_comp c f g a p

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted
