import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleCoefficientChange
import Mathlib.CategoryTheory.Whiskering

/-! # Unit and composition of coefficient change in the actual rule quotient

The semantic components act identically on the test carriers. The components
in the rule quotient are the unique preimages of these transports after
inserting the comparisons supplied by recursive rule evaluation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules

open CategoryTheory
variable {D : DiagramSignature} {k R S T U : Type u}
variable [CommRing k] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable (P : Presentation D k) (c : k →+* R)

private theorem restriction_id (X : Type u) [CommRing X] [a : Algebra R X] :
    ((algebraMap R X).comp (RingHom.id R)).toAlgebra = a :=
  by rw [RingHom.comp_id, toAlgebra_algebraMap]

private theorem mapData_id (A : SemanticData D R) : A.map (RingHom.id R) = A := by
  have h : (A.map (RingHom.id R)).coefficients = A.coefficients := by
    rw [coefficients_map]
    apply SyntaxData.ext
    · funext p j
      exact MvPolynomial.map_id _
    · rfl
    · rfl
    · rfl
    · rfl
  rw [← evaluate_coefficients (A.map (RingHom.id R)), h, evaluate_coefficients]

private theorem mapData_comp (f : R →+* S) (g : S →+* T) (A : SemanticData D R) :
    (A.map f).map g = A.map (g.comp f) := rfl

private theorem transport_carrier {A B : SemanticObject P c} (h : A = B)
    {X : Type u} [CommRing X] [Algebra R X] (i : Fin D.carrierCount)
    (x : Fin (D.rank i) → X) : (eqToHom h : A ⟶ B).onCarrier i x = x := by
  cases h
  rfl

private theorem semanticUnit_eq (A : SemanticObject P c) :
    (semanticBaseChange (RingHom.id R) P c).obj A = A :=
  Subtype.ext (mapData_id A.val)

private theorem semanticComp_eq (f : R →+* S) (g : S →+* T) (A : SemanticObject P c) :
    (semanticBaseChange f P c ⋙ semanticBaseChange g P (f.comp c)).obj A =
      (semanticBaseChange (g.comp f) P c).obj A :=
  Subtype.ext (mapData_comp f g A.val)

/-- Restriction along the identity acts by the identity on every test carrier. -/
def semanticBaseChangeUnit : semanticBaseChange (RingHom.id R) P c ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => eqToIso (semanticUnit_eq P c A)) (by
    intro A B m
    apply SemanticComparison.ext
    funext X _ a i
    apply LinearEquiv.ext
    intro x
    change (eqToHom (semanticUnit_eq P c B)).onCarrier i
      ((m.map (RingHom.id R)).onCarrier i x) =
      m.onCarrier i ((eqToHom (semanticUnit_eq P c A)).onCarrier i x)
    rw [transport_carrier, transport_carrier]
    change @SemanticComparison.onCarrier _ _ _ _ _ m X _ (((algebraMap R X).comp (RingHom.id R)).toAlgebra) i x =
      @SemanticComparison.onCarrier _ _ _ _ _ m X _ a i x
    rw [restriction_id])

/-- Successive restriction acts on the same natural maps as restriction along
the composite. At ground rings this is entrywise composition of the ring maps. -/
def semanticBaseChangeComp (f : R →+* S) (g : S →+* T) :
    semanticBaseChange f P c ⋙ semanticBaseChange g P (f.comp c) ≅
      semanticBaseChange (g.comp f) P c :=
  NatIso.ofComponents (fun A => eqToIso (semanticComp_eq P c f g A)) (by
    intro A B m
    apply SemanticComparison.ext
    funext X _ _ i
    apply LinearEquiv.ext
    intro x
    change (eqToHom (semanticComp_eq P c f g B)).onCarrier i
      (((m.map f).map g).onCarrier i x) =
      (m.map (g.comp f)).onCarrier i
        ((eqToHom (semanticComp_eq P c f g A)).onCarrier i x)
    rw [transport_carrier, transport_carrier]; rfl)

private def evaluatedUnit :
    changeWords P c (RingHom.id R) ⋙ actualEvaluation P c ≅ (𝟭 _) ⋙ actualEvaluation P c :=
  actualEvaluation_baseChange P c (RingHom.id R) ≪≫
    Functor.isoWhiskerLeft (actualEvaluation P c) (semanticBaseChangeUnit P c)

private def evaluatedComp (f : R →+* S) (g : S →+* T) :
    (changeWords P c f ⋙ changeWords P (f.comp c) g) ⋙ actualEvaluation P (g.comp (f.comp c)) ≅
      changeWords P c (g.comp f) ⋙ actualEvaluation P ((g.comp f).comp c) :=
  Functor.isoWhiskerLeft (changeWords P c f) (actualEvaluation_baseChange P (f.comp c) g) ≪≫
    Functor.isoWhiskerRight (actualEvaluation_baseChange P c f) (semanticBaseChange g P (f.comp c)) ≪≫
    Functor.isoWhiskerLeft (actualEvaluation P c) (semanticBaseChangeComp P c f g) ≪≫
    (actualEvaluation_baseChange P c (g.comp f)).symm

/-- The equality of evaluated objects witnessing the single-stage comparison. -/
theorem changedEvaluation_eq (f : R →+* S) (x : SyntaxGroupoid (presentation P c)) :
    (actualEvaluation P (f.comp c)).obj ((changeWords P c f).obj x) =
      (semanticBaseChange f P c).obj ((actualEvaluation P c).obj x) :=
  Subtype.ext (congrArg (fun X : SemanticObject (rawPresentation D k) (f.comp c) => X.val)
    (eval_changedCandidate P c f x.as.as.candidate))

/-- Evaluation of a changed comparison has the original functions at each
restricted test algebra. The endpoint transports act as identities there. -/
theorem changedEvaluation_onCarrier (f : R →+* S)
    {x y : SyntaxGroupoid (presentation P c)} (m : x ⟶ y)
    (X : Type u) [CommRing X] [Algebra S X] (i : Fin D.carrierCount)
    (v : Fin (D.rank i) → X) :
    ((actualEvaluation P (f.comp c)).map ((changeWords P c f).map m)).onCarrier i v =
      (letI : Algebra R X := ((algebraMap S X).comp f).toAlgebra
       ((actualEvaluation P c).map m).onCarrier i v) := by
  have naturality := (actualEvaluation_baseChange P c f).hom.naturality m
  have carrier := congrArg (fun a => a.onCarrier (S := X) i v) naturality
  change (eqToHom (changedEvaluation_eq P c f y)).onCarrier i
      (((actualEvaluation P (f.comp c)).map ((changeWords P c f).map m)).onCarrier i v) =
    ((semanticBaseChange f P c).map ((actualEvaluation P c).map m)).onCarrier i
      ((eqToHom (changedEvaluation_eq P c f x)).onCarrier i v) at carrier
  simpa only [transport_carrier] using carrier

/-- The identity coefficient comparison is a comparison word of the original quotient. -/
def changeWordsUnit : changeWords P c (RingHom.id R) ≅ 𝟭 _ :=
  Functor.fullyFaithfulCancelRight (actualEquivalence P c).functor (evaluatedUnit P c)

/-- The composition comparison in the original quotient is lifted through
the actual evaluation equivalence. -/
def changeWordsComp (f : R →+* S) (g : S →+* T) :
    changeWords P c f ⋙ changeWords P (f.comp c) g ≅ changeWords P c (g.comp f) :=
  Functor.fullyFaithfulCancelRight (actualEquivalence P ((g.comp f).comp c)).functor
    (evaluatedComp P c f g)

/-- Unit compatibility for the actual coefficient-evaluation isomorphism. -/
theorem actualEvaluation_baseChange_unit (x : SyntaxGroupoid (presentation P c)) :
    (actualEvaluation P c).map ((changeWordsUnit P c).hom.app x) =
      (actualEvaluation_baseChange P c (RingHom.id R)).hom.app x ≫
        (semanticBaseChangeUnit P c).hom.app ((actualEvaluation P c).obj x) := by
  change (actualEquivalence P c).functor.map
    ((actualEquivalence P c).functor.preimage _) = _
  rw [Functor.map_preimage]
  rfl

private theorem eval_comp_hom (f : R →+* S) (g : S →+* T)
    (x : SyntaxGroupoid (presentation P c)) :
    (actualEvaluation P ((g.comp f).comp c)).map ((changeWordsComp P c f g).hom.app x) =
      (actualEvaluation_baseChange P (f.comp c) g).hom.app ((changeWords P c f).obj x) ≫
        (semanticBaseChange g P (f.comp c)).map ((actualEvaluation_baseChange P c f).hom.app x) ≫
        (semanticBaseChangeComp P c f g).hom.app ((actualEvaluation P c).obj x) ≫
        (actualEvaluation_baseChange P c (g.comp f)).inv.app x := by
  change (actualEquivalence P ((g.comp f).comp c)).functor.map
    ((actualEquivalence P ((g.comp f).comp c)).functor.preimage ((evaluatedComp P c f g).hom.app x)) = _
  rw [Functor.map_preimage]
  rfl

/-- The two-stage pasting agrees with evaluation of the composite comparison
word, followed by the original comparison for the composite ring map. -/
theorem actualEvaluation_baseChange_comp (f : R →+* S) (g : S →+* T)
    (x : SyntaxGroupoid (presentation P c)) :
    (actualEvaluation P ((g.comp f).comp c)).map ((changeWordsComp P c f g).hom.app x) ≫
        (actualEvaluation_baseChange P c (g.comp f)).hom.app x =
      (actualEvaluation_baseChange P (f.comp c) g).hom.app ((changeWords P c f).obj x) ≫
        (semanticBaseChange g P (f.comp c)).map ((actualEvaluation_baseChange P c f).hom.app x) ≫
        (semanticBaseChangeComp P c f g).hom.app ((actualEvaluation P c).obj x) := by
  simp only [eval_comp_hom, Category.assoc, Iso.inv_hom_id_app]
  let a := (actualEvaluation_baseChange P (f.comp c) g).hom.app ((changeWords P c f).obj x)
  let b := (semanticBaseChange g P (f.comp c)).map ((actualEvaluation_baseChange P c f).hom.app x)
  let d := (semanticBaseChangeComp P c f g).hom.app ((actualEvaluation P c).obj x)
  exact congrArg (fun m => a ≫ b ≫ m) (Category.comp_id d)

/-- Evaluation of the quotient unit word transports equal semantic objects. -/
theorem eval_unit_transport (x : SyntaxGroupoid (presentation P c)) :
    ∃ h, (actualEvaluation P c).map ((changeWordsUnit P c).hom.app x) = eqToHom h := by
  rw [actualEvaluation_baseChange_unit]
  let hx := changedEvaluation_eq P c (RingHom.id R) x
  let hy := semanticUnit_eq P c ((actualEvaluation P c).obj x)
  refine ⟨hx.trans hy, ?_⟩
  exact eqToHom_trans hx hy

/-- Evaluation of the quotient composition word transports equal semantic objects. -/
theorem eval_comp_transport (f : R →+* S) (g : S →+* T)
    (x : SyntaxGroupoid (presentation P c)) :
    ∃ h, (actualEvaluation P ((g.comp f).comp c)).map
      ((changeWordsComp P c f g).hom.app x) = eqToHom h := by
  rw [eval_comp_hom]
  let hx := changedEvaluation_eq P (f.comp c) g ((changeWords P c f).obj x)
  let hy := changedEvaluation_eq P c f x
  let hz := semanticComp_eq P c f g ((actualEvaluation P c).obj x)
  let hw := (changedEvaluation_eq P c (g.comp f) x).symm
  let B := semanticBaseChange g P (f.comp c)
  refine ⟨hx.trans ((congrArg B.obj hy).trans (hz.trans hw)), ?_⟩
  change eqToHom hx ≫ B.map (eqToHom hy) ≫ eqToHom hz ≫ eqToHom hw = _
  simp only [eqToHom_map, eqToHom_trans]

private theorem eval_changed_transport (f : R →+* S)
    {x y : SyntaxGroupoid (presentation P c)} (m : x ⟶ y)
    (h : (actualEvaluation P c).obj x = (actualEvaluation P c).obj y)
    (hm : (actualEvaluation P c).map m = eqToHom h) :
    ∃ h', (actualEvaluation P (f.comp c)).map ((changeWords P c f).map m) = eqToHom h' := by
  change ∃ h', (actualEquivalence P (f.comp c)).functor.map
    ((actualEquivalence P (f.comp c)).functor.preimage _) = eqToHom h'
  rw [Functor.map_preimage]
  let hx := changedEvaluation_eq P c f x
  let hy := (changedEvaluation_eq P c f y).symm
  let B := semanticBaseChange f P c
  refine ⟨hx.trans ((congrArg B.obj h).trans hy), ?_⟩
  change eqToHom hx ≫ B.map ((actualEvaluation P c).map m) ≫ eqToHom hy = _
  rw [hm, eqToHom_map]
  simp only [eqToHom_trans]

/-- Associativity of the semantic comparisons at every object. -/
theorem semanticBaseChange_assoc (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (A : SemanticObject P c) :
    (semanticBaseChange h P (g.comp (f.comp c))).map ((semanticBaseChangeComp P c f g).hom.app A) ≫
        (semanticBaseChangeComp P c (g.comp f) h).hom.app A =
      (semanticBaseChangeComp P (f.comp c) g h).hom.app ((semanticBaseChange f P c).obj A) ≫
        (semanticBaseChangeComp P c f (h.comp g)).hom.app A := by
  change (semanticBaseChange h P (g.comp (f.comp c))).map
      (eqToHom (semanticComp_eq P c f g A)) ≫ eqToHom (semanticComp_eq P c (g.comp f) h A) =
    eqToHom (semanticComp_eq P (f.comp c) g h ((semanticBaseChange f P c).obj A)) ≫
      eqToHom (semanticComp_eq P c f (h.comp g) A)
  simp only [eqToHom_map, eqToHom_trans]

/-- The left unit triangle of semantic coefficient restriction. -/
theorem semanticBaseChange_leftUnit (f : R →+* S) (A : SemanticObject P c) :
    (semanticBaseChangeComp P c (RingHom.id R) f).hom.app A =
      (semanticBaseChange f P c).map ((semanticBaseChangeUnit P c).hom.app A) := by
  change eqToHom (semanticComp_eq P c (RingHom.id R) f A) =
    (semanticBaseChange f P c).map (eqToHom (semanticUnit_eq P c A))
  rw [eqToHom_map]

/-- The right unit triangle of semantic coefficient restriction. -/
theorem semanticBaseChange_rightUnit (f : R →+* S) (A : SemanticObject P c) :
    (semanticBaseChangeComp P c f (RingHom.id S)).hom.app A =
      (semanticBaseChangeUnit P (f.comp c)).hom.app ((semanticBaseChange f P c).obj A) := by
  change eqToHom (semanticComp_eq P c f (RingHom.id S) A) =
    eqToHom (semanticUnit_eq P (f.comp c) ((semanticBaseChange f P c).obj A))
  rfl

/-- The associativity coherence diagram of the actual quotient, computed by faithful evaluation. -/
theorem changeWords_assoc (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (x : SyntaxGroupoid (presentation P c)) :
    (changeWords P (g.comp (f.comp c)) h).map ((changeWordsComp P c f g).hom.app x) ≫
        (changeWordsComp P c (g.comp f) h).hom.app x =
      (changeWordsComp P (f.comp c) g h).hom.app ((changeWords P c f).obj x) ≫
        (changeWordsComp P c f (h.comp g)).hom.app x := by
  apply (actualEquivalence P ((h.comp (g.comp f)).comp c)).functor.map_injective
  let E := actualEvaluation P ((h.comp (g.comp f)).comp c)
  let a := (changeWords P (g.comp (f.comp c)) h).map ((changeWordsComp P c f g).hom.app x)
  let b := (changeWordsComp P c (g.comp f) h).hom.app x
  let d := (changeWordsComp P (f.comp c) g h).hom.app ((changeWords P c f).obj x)
  let e := (changeWordsComp P c f (h.comp g)).hom.app x
  change E.map (a ≫ b) = E.map (d ≫ e)
  obtain ⟨hh, hhh⟩ := eval_comp_transport P c f g x
  obtain ⟨ha, ha'⟩ := eval_changed_transport P ((g.comp f).comp c) h _ hh hhh
  obtain ⟨hb, hb'⟩ := eval_comp_transport P c (g.comp f) h x
  obtain ⟨hd, hd'⟩ := eval_comp_transport P (f.comp c) g h ((changeWords P c f).obj x)
  obtain ⟨he, he'⟩ := eval_comp_transport P c f (h.comp g) x
  calc
    E.map (a ≫ b) = E.map a ≫ E.map b := E.map_comp a b
    _ = eqToHom ha ≫ eqToHom hb := congrArg₂ (· ≫ ·) ha' hb'
    _ = eqToHom hd ≫ eqToHom he := (eqToHom_trans ha hb).trans (eqToHom_trans hd he).symm
    _ = E.map d ≫ E.map e := congrArg₂ (· ≫ ·) hd'.symm he'.symm
    _ = E.map (d ≫ e) := (E.map_comp d e).symm

/-- The left coefficient unit triangle in the actual rule quotient. -/
theorem changeWords_leftUnit (f : R →+* S) (x : SyntaxGroupoid (presentation P c)) :
    (changeWordsComp P c (RingHom.id R) f).hom.app x =
      (changeWords P c f).map ((changeWordsUnit P c).hom.app x) := by
  apply (actualEquivalence P (f.comp c)).functor.map_injective
  change (actualEvaluation P (f.comp c)).map _ = (actualEvaluation P (f.comp c)).map _
  obtain ⟨_, left⟩ := eval_comp_transport P c (RingHom.id R) f x
  obtain ⟨a, ha⟩ := eval_unit_transport P c x
  obtain ⟨_, right⟩ := eval_changed_transport P c f _ a ha
  exact left.trans right.symm

/-- The right coefficient unit triangle in the actual rule quotient. -/
theorem changeWords_rightUnit (f : R →+* S) (x : SyntaxGroupoid (presentation P c)) :
    (changeWordsComp P c f (RingHom.id S)).hom.app x =
      (changeWordsUnit P (f.comp c)).hom.app ((changeWords P c f).obj x) := by
  apply (actualEquivalence P (f.comp c)).functor.map_injective
  change (actualEvaluation P (f.comp c)).map _ = (actualEvaluation P (f.comp c)).map _
  obtain ⟨_, left⟩ := eval_comp_transport P c f (RingHom.id S) x
  obtain ⟨_, right⟩ := eval_unit_transport P (f.comp c) ((changeWords P c f).obj x)
  exact left.trans right.symm

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
