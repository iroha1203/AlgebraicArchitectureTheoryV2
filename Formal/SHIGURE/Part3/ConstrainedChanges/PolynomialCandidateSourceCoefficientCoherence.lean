import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceCoefficients

/-! # Coherence of coefficient restriction at the original Part I pullback

The comparison is natural in all arrows of the original rule quotient. Its
unit and composition diagrams compare the actual transported rule words,
including their images under the genuine pullback of the original word.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R S U T : Type u}
variable [CommRing k] [CommRing R] [CommRing S] [CommRing U] [CommRing T]
variable {D : NamedSource V k}
variable (I : D.Interpreted) (c : k →+* R)

private abbrev restrictTest (f : R →+* S) (a : Algebra S T) : Algebra R T :=
  ((@algebraMap S T _ _ a).comp f).toAlgebra

private abbrev Rules (c : k →+* R) :=
  SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c)

private def vertexReadout (c : k →+* R) (a : Algebra R T) (v : Fin V.vertexCount) :
    SemanticObject I.generator.presentation c ⥤ SHIGURE.Model (D.namedTheory v) where
  obj A := by
    letI : Algebra R T := a
    exact I.modelAt c A v T
  map {A B} m := by
    letI : Algebra R T := a
    exact (I.vertexModelIso c (A := A) (B := B) m v T).hom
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
    SemanticObject I.generator.presentation c ⥤ SHIGURE.Model (D.namedTheory s) :=
  I.vertexReadout c a t ⋙ (I.wordInterpretation p).pullback

/-- Read the genuine pullback model of the endpoint of the given word
as a functor of each rule and every comparison in the rule quotient. -/
def actualWordReadout (a : Algebra R T) {s t : Fin V.vertexCount} (p : V.Word s t) :
    Rules (I := I) c ⥤ SHIGURE.Model (D.namedTheory s) :=
  PolynomialRules.actualEvaluation I.generator.presentation c ⋙ I.wordReadout c a p

private theorem transport_onSort {Q : Theory} {A B : SHIGURE.Model Q}
    (h : A = B) (s : Q.signature.SortType) :
    HEq ((eqToHom h : A ⟶ B).hom.onSort s) (id : A.obj.carrier s → A.obj.carrier s) := by
  cases h
  rfl

section
variable (f : R →+* S)

/-- Both the source and the pulled back target maps of the full original
model comparison can be read after coefficient change, on each sort. -/
theorem actualComparison_vertex_coefficientChange [Algebra S T]
    {x y : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c)} (m : x ⟶ y)
    (v : Fin V.vertexCount) :
    let F := PolynomialRules.changeWords I.generator.presentation c f
    let m' := I.actualComparisonEquiv (f.comp c) (F.obj x) (F.obj y) (F.map m)
    (m'.vertex v T).hom.hom.onSort =
      (letI : Algebra R T := restrictTest f inferInstance
       ((I.actualComparisonEquiv c x y m).vertex v T).hom.hom.onSort) := by
  dsimp only
  rw [I.actualComparisonEquiv_apply, I.actualComparisonEquiv_apply]
  funext s w
  cases s with
  | none => rfl
  | some s => exact PolynomialRules.changedEvaluation_onCarrier I.generator.presentation c f m T s.down.val w

/-- The changed comparison at the end of a word commutes with the genuine
pullback on each of the source sorts. -/
theorem actualComparison_pullback_coefficientChange [Algebra S T]
    {x y : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c)} (m : x ⟶ y)
    {a b : Fin V.vertexCount} (p : V.Word a b) :
    let F := PolynomialRules.changeWords I.generator.presentation c f
    let m' := I.actualComparisonEquiv (f.comp c) (F.obj x) (F.obj y) (F.map m)
    ((I.wordInterpretation p).pullbackStructureMap (m'.vertex b T).hom).onSort =
      (letI : Algebra R T := restrictTest f inferInstance
       ((I.wordInterpretation p).pullbackStructureMap
         ((I.actualComparisonEquiv c x y m).vertex b T).hom).onSort) := by
  funext s w
  exact congrFun (congrFun (I.actualComparison_vertex_coefficientChange (T := T) c f m b)
    ((I.wordInterpretation p).onSort s)) w

end

/-- The coefficient comparison is natural in every original rule comparison
and lies in the model category of the real start vertex of the word. -/
def actualWordChi (f : R →+* S) (a : Algebra S T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    PolynomialRules.changeWords I.generator.presentation c f ⋙ I.actualWordReadout (f.comp c) a p ≅
      I.actualWordReadout c (restrictTest f a) p := by
  letI : Algebra S T := a
  refine NatIso.ofComponents (fun x => I.actualWordPullbackCoefficientIso c f (T := T) x p) ?_
  intro x y m
  apply ObjectProperty.hom_ext
  apply StructureMap.ext
  intro q w
  let F := PolynomialRules.changeWords I.generator.presentation c f
  let J := (I.wordInterpretation p).pullback
  let hx := I.actualModelAt_coefficientChange (T := T) c f x t
  let hy := I.actualModelAt_coefficientChange (T := T) c f y t
  have tx := eq_of_heq (transport_onSort (congrArg J.obj hx) q)
  have ty := eq_of_heq (transport_onSort (congrArg J.obj hy) q)
  change (J.map (eqToHom hy)).hom.onSort q
      (((I.actualWordReadout (f.comp c) a p).map (F.map m)).hom.onSort q w) =
    ((I.actualWordReadout c (restrictTest f a) p).map m).hom.onSort q
      ((J.map (eqToHom hx)).hom.onSort q w)
  simpa only [eqToHom_map, tx, ty, id_eq] using
    congrFun (congrFun (I.actualComparison_pullback_coefficientChange (T := T) c f m p) q) w

/-- This identifies the components of the natural comparison with the
comparison whose full named state square is proved for the actual word. -/
theorem actualWordChi_app (f : R →+* S) (a : Algebra S T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (I := I) c) :
    (I.actualWordChi c f a p).app x =
      (letI : Algebra S T := a
       I.actualWordPullbackCoefficientIso c f x p) := rfl

private theorem chi_transport (f : R →+* S) (a : Algebra S T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (I := I) c) :
    ∃ h, (I.actualWordChi c f a p).hom.app x = eqToHom h := by
  letI : Algebra S T := a
  change ∃ h, (I.wordInterpretation p).pullback.map
    (eqToHom (I.actualModelAt_coefficientChange (T := T) c f x t)) = eqToHom h
  rw [eqToHom_map]
  exact ⟨_, rfl⟩

private theorem wordReadout_unit_transport (a : Algebra R T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (I := I) c) :
    ∃ h, (I.actualWordReadout c a p).map
      ((PolynomialRules.changeWordsUnit I.generator.presentation c).hom.app x) = eqToHom h := by
  obtain ⟨h, hh⟩ := PolynomialRules.eval_unit_transport I.generator.presentation c x
  refine ⟨congrArg (I.wordReadout c a p).obj h, ?_⟩
  change (I.wordReadout c a p).map
    ((PolynomialRules.actualEvaluation I.generator.presentation c).map _) = _
  rw [hh, eqToHom_map]

private theorem wordReadout_comp_transport (f : R →+* S) (g : S →+* U) (a : Algebra U T)
    {s t : Fin V.vertexCount} (p : V.Word s t) (x : Rules (I := I) c) :
    ∃ h, (I.actualWordReadout ((g.comp f).comp c) a p).map
      ((PolynomialRules.changeWordsComp I.generator.presentation c f g).hom.app x) = eqToHom h := by
  obtain ⟨h, hh⟩ := PolynomialRules.eval_comp_transport I.generator.presentation c f g x
  let F := I.wordReadout ((g.comp f).comp c) a p
  refine ⟨congrArg F.obj h, ?_⟩
  change F.map ((PolynomialRules.actualEvaluation I.generator.presentation ((g.comp f).comp c)).map _) = _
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
      (Functor.isoWhiskerRight (PolynomialRules.changeWordsUnit I.generator.presentation c)
        (I.actualWordReadout c a p)).hom := by
  apply NatTrans.ext
  funext x
  obtain ⟨_, h₁⟩ := I.chi_transport c (RingHom.id R) a p x
  obtain ⟨_, h₂⟩ := I.wordReadout_unit_transport c a p x
  change (I.actualWordChi c (RingHom.id R) a p).hom.app x ≫
      (eqToHom (congrArg (fun b => I.actualWordReadout c b p) (restrictTest_id a))).app x =
      (I.actualWordReadout c a p).map
        ((PolynomialRules.changeWordsUnit I.generator.presentation c).hom.app x)
  simp only [h₁, h₂, eqToHom_app, eqToHom_trans]

/-- The two-stage comparison equals the comparison for the composite
after applying the actual rule composition comparison in the pullback. -/
theorem actualWordChi_comp (f : R →+* S) (g : S →+* U) (a : Algebra U T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    (Functor.isoWhiskerLeft (PolynomialRules.changeWords I.generator.presentation c f)
        (I.actualWordChi (f.comp c) g a p)).hom ≫
        (I.actualWordChi c f (restrictTest g a) p).hom =
      (Functor.isoWhiskerRight (PolynomialRules.changeWordsComp I.generator.presentation c f g)
        (I.actualWordReadout ((g.comp f).comp c) a p)).hom ≫
        (I.actualWordChi c (g.comp f) a p).hom := by
  apply NatTrans.ext
  funext x
  obtain ⟨_, h₁⟩ := I.chi_transport (f.comp c) g a p
    ((PolynomialRules.changeWords I.generator.presentation c f).obj x)
  obtain ⟨_, h₂⟩ := I.chi_transport c f (restrictTest g a) p x
  obtain ⟨_, h₃⟩ := I.wordReadout_comp_transport c f g a p x
  obtain ⟨_, h₄⟩ := I.chi_transport c (g.comp f) a p x
  change (I.actualWordChi (f.comp c) g a p).hom.app
      ((PolynomialRules.changeWords I.generator.presentation c f).obj x) ≫
      (I.actualWordChi c f (restrictTest g a) p).hom.app x =
    (I.actualWordReadout ((g.comp f).comp c) a p).map
      ((PolynomialRules.changeWordsComp I.generator.presentation c f g).hom.app x) ≫
      (I.actualWordChi c (g.comp f) a p).hom.app x
  simp only [h₁, h₂, h₃, h₄, eqToHom_trans]

/-- The unit equality is an equality of natural isomorphisms and therefore
identifies their inverse transformations as well. -/
theorem actualWordChi_unit_iso (a : Algebra R T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    I.actualWordChi c (RingHom.id R) a p ≪≫
        eqToIso (congrArg (fun b => I.actualWordReadout c b p) (restrictTest_id a)) =
      Functor.isoWhiskerRight (PolynomialRules.changeWordsUnit I.generator.presentation c)
        (I.actualWordReadout c a p) := by
  apply Iso.ext
  exact I.actualWordChi_unit c a p

/-- The composite equality identifies the forward and inverse comparisons
on the actual pullback model functors. -/
theorem actualWordChi_comp_iso (f : R →+* S) (g : S →+* U) (a : Algebra U T)
    {s t : Fin V.vertexCount} (p : V.Word s t) :
    Functor.isoWhiskerLeft (PolynomialRules.changeWords I.generator.presentation c f)
        (I.actualWordChi (f.comp c) g a p) ≪≫
        I.actualWordChi c f (restrictTest g a) p =
      Functor.isoWhiskerRight (PolynomialRules.changeWordsComp I.generator.presentation c f g)
        (I.actualWordReadout ((g.comp f).comp c) a p) ≪≫
        I.actualWordChi c (g.comp f) a p := by
  apply Iso.ext
  exact I.actualWordChi_comp c f g a p

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
