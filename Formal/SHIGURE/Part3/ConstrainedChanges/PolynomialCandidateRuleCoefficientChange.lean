import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization

/-! # Coefficient change on the original polynomial rules and their quotient

The generator name and the variable label stay fixed. Every entry, retained
parameter and inverse unit parameter is sent through the ring homomorphism.
The action on a closed expression is exactly `RuleMap.expression`; its value
commutes with restriction of the original natural operations. Full faithfulness
lifts the transported comparison to its single-letter representative in the
actual quotient.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules

open CategoryTheory
variable {D : DiagramSignature} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T]
variable (P : Presentation D k) (c : k →+* R) (f : R →+* T)

/-- Change all ring entries of the matrix and retained parameter rule. -/
def Entries.map (m : Entries D R) : Entries D T where
  edge e := (m.edge e).map f
  frame a := (m.frame a).map f
  backward a := (m.backward a).map f
  parameter i := f (m.parameter i)

/-- Coefficient change for every independent data type of the rule system. -/
def mapValue : ∀ i, Value P c i → Value P (f.comp c) i
  | .polynomial _, x => ⟨MvPolynomial.map f x.down⟩
  | .matrices, x => ⟨x.down.map f⟩
  | .record, x => (semanticBaseChange f P.comparisonAmbient c).obj x

/-- Original scalar parameters change by the ring map, while variable labels remain fixed. -/
def mapParam : ∀ r, Param P R r → Param P T r
  | .scalar _, p => ⟨f p.down⟩
  | .variable _, p => p
  | .plus _, p | .times _, p => p
  | .entries, m => ⟨m.down.map f⟩
  | .assemble, t => ⟨fun i => f (t.down i)⟩

/-- Changing a numbered list of operands agrees with changing the original typed operands. -/
private theorem unnumber_map (r : Symbol D)
    (x : ∀ i, Value P c ((shape D).inputType r i)) :
    (number r (Value P (f.comp c))).symm (fun i => mapValue P c f _ (x i)) =
    fun j => mapValue P c f _ ((number r (Value P c)).symm x j) := by
  obtain ⟨y, rfl⟩ := (number r (Value P c)).surjective x
  change (number r (Value P (f.comp c))).symm ((number r (Value P (f.comp c)))
    (fun i => mapValue P c f _ (y i))) = _
  simp only [Equiv.symm_apply_apply]

/-- Every primitive domain is preserved, including the residual equations of the final assembly. -/
private theorem domain_map (r : Symbol D) (p : Param P R r)
    (x : ∀ i, Value P c (inputKind r i)) (hx : Domain P c r p x) :
    Domain P (f.comp c) r (mapParam P f r p) (fun i => mapValue P c f _ (x i)) := by
  cases r with
  | scalar | «variable» | plus | times | entries => trivial
  | assemble => exact syntaxAdmissible_map f P c (assemble P c x) p.down hx

/-- Compatibility of all six primitive interpretations with arbitrary coefficient maps. -/
private theorem interpret_map (r : Symbol D) (p : Param P R r)
    (x : ∀ i, Value P c (inputKind r i)) (hx : Domain P c r p x) :
    mapValue P c f _ (interpret P c r p x hx) =
    interpret P (f.comp c) r (mapParam P f r p) (fun i => mapValue P c f _ (x i))
      (domain_map P c f r p x hx) := by
  cases r with
  | scalar => exact congrArg ULift.up (MvPolynomial.map_C f _)
  | «variable» => exact congrArg ULift.up (MvPolynomial.map_X f _)
  | plus => exact congrArg ULift.up (map_add (MvPolynomial.map f) _ _)
  | times => exact congrArg ULift.up (map_mul (MvPolynomial.map f) _ _)
  | entries => rfl
  | assemble => exact Subtype.ext (evaluate_map f (assemble P c x)).symm

/-- This is a genuine same-symbol map of the original RuleData, hence acts on the original syntax. -/
def changeRules : RuleMap (data P c) (data P (f.comp c)) where
  onData := mapValue P c f
  onParameter := mapParam P f
  domain_mem := by
    intro r z
    change Domain P (f.comp c) r _ ((number r (Value P (f.comp c))).symm _)
    rw [unnumber_map P c f]
    exact domain_map P c f r z.val.1 _ z.property
  interpret_comm := by
    intro r z
    let x := (number r (Value P c)).symm z.val.2
    let y := (number r (Value P (f.comp c))).symm
      (fun i => mapValue P c f _ (z.val.2 i))
    let p := mapParam P f r z.val.1
    have hxy : y = fun i => mapValue P c f _ (x i) := unnumber_map P c f r z.val.2
    have hy : Domain P (f.comp c) r p y := by
      rw [hxy]
      exact domain_map P c f r z.val.1 x z.property
    change mapValue P c f _ (interpret P c r z.val.1 x z.property) =
      interpret P (f.comp c) r p y hy
    have commutes (v : ∀ i, Value P (f.comp c) (inputKind r i))
        (he : v = fun i => mapValue P c f _ (x i))
        (hv : Domain P (f.comp c) r p v) :
        mapValue P c f _ (interpret P c r z.val.1 x z.property) =
          interpret P (f.comp c) r p v hv := by
      subst v
      exact interpret_map P c f r z.val.1 x z.property
    exact commutes y hxy hy

/-- Transported syntax evaluates to coefficient change of the original natural records. -/
theorem eval_changedCandidate (e : RuleCandidate (data P c) (shape D).outputType) :
    ((changeRules P c f).candidate e).eval = (semanticBaseChange f P.comparisonAmbient c).obj e.eval :=
  (changeRules P c f).eval_candidate e

/-- The transported vertex keeps the recursively changed original closed expression. -/
def changeWordObject (x : SyntaxGroupoid (presentation P c)) :
    SyntaxGroupoid (presentation P (f.comp c)) :=
  ⟨⟨⟨(changeRules P c f).candidate x.as.as.candidate⟩⟩⟩

/-- The two semantic objects are equal on the nose, before transporting any word. -/
def changedObjectIso (x : SyntaxGroupoid (presentation P c)) :
    (actualEvaluation P (f.comp c)).obj (changeWordObject P c f x) ≅
      (semanticBaseChange f P c).obj ((actualEvaluation P c).obj x) :=
  eqToIso (Subtype.ext (congrArg (fun X : SemanticObject P.comparisonAmbient (f.comp c) => X.val)
    (eval_changedCandidate P c f x.as.as.candidate)))

/-- Coefficient change of the presented groupoid sends each word to the letter of
its coefficient-changed comparison between the recursively changed endpoints. -/
def changeWords : SyntaxGroupoid (presentation P c) ⥤ SyntaxGroupoid (presentation P (f.comp c)) := by
  let E := actualEquivalence P (f.comp c)
  let A := actualEvaluation P c ⋙ semanticBaseChange f P c
  let h := changedObjectIso P c f
  exact
    { obj := changeWordObject P c f
      map := fun {x y} g => E.functor.preimage ((h x).hom ≫ A.map g ≫ (h y).inv)
      map_id := by
        intro x
        apply E.functor.map_injective
        rw [Functor.map_preimage, A.map_id, E.functor.map_id]
        exact (congrArg ((h x).hom ≫ ·) (Category.id_comp (h x).inv)).trans (h x).hom_inv_id
      map_comp := by
        intro x y z g g'
        apply E.functor.map_injective
        simp [Functor.map_preimage, Category.assoc] }

/-- Naturality for the original `evaluationFunctor` on every comparison word and
every ring homomorphism; the components come from recursive rule evaluation. -/
def actualEvaluation_baseChange :
    changeWords P c f ⋙ actualEvaluation P (f.comp c) ≅ actualEvaluation P c ⋙ semanticBaseChange f P c :=
  NatIso.ofComponents (changedObjectIso P c f) (by
    intro x y g
    change (actualEquivalence P (f.comp c)).functor.map
      ((actualEquivalence P (f.comp c)).functor.preimage _) ≫ _ = _
    rw [Functor.map_preimage]
    simp [Category.assoc])

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
