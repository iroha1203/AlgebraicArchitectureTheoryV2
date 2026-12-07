import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointObjectIso

/-! # The original endpoint object square for a change of test algebra

The diagram comparison is the proven original diagram equality. Its
compatibility with the original α follows from the coefficient law for the
whole component isomorphism and the endpoint source equalities.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialIndexedCoefficients PolynomialSupportedTerminals
  FinitePolynomialEndpointAbsolute FinitePolynomialCandidateBaseChange
  Pseudofunctor.CoGrothendieck

/-- The forward total map of an equality in a diagram presentation is the
equality of the corresponding whole endpoint objects. -/
private theorem coreMap_eqToHom_hom {C A : Type*} [Category C] [Category A]
    (F : C ⥤ Core A) {X Y : C} (p : X = Y) :
    (F.map (eqToHom p)).iso.hom = eqToHom (congrArg (fun z => (F.obj z).of) p) := by
  exact eqToHom_map (F ⋙ Core.inclusion A) p

/-- Project the actual pasted core comparison to the underlying native isomorphism. -/
private theorem coreIsoPaste {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M W : Core D} {X Z : Core C}
    (e : M ≅ F.core.obj X) (α : X ≅ Z) (δ : F.core.obj Z ≅ W)
    (moved : M ≅ W) (p : moved = e ≪≫ F.core.mapIso α ≪≫ δ) :
    moved.hom.iso = e.hom.iso ≪≫ F.mapIso α.hom.iso ≪≫ δ.hom.iso := by
  subst moved
  apply Iso.ext
  rfl

/-- Equality transport along the source model inclusion is its image under
the usual functorial equality comparison. -/
private theorem mapSymmEqToIso {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (p : X = Y) :
    F.mapIso (eqToIso p).symm = eqToIso (congrArg F.obj p.symm) := by
  cases p
  simp only [eqToIso_refl, Iso.refl_symm, Functor.mapIso_refl]

/-- Bring the whole native compatibility equation back to the endpoint
core without changing either endpoint's comparison. -/
private theorem coreEndpointHom_of_paste {C A : Type*} [Groupoid C] [Category A]
    (F : C ⥤ Core A) (a : Core A) {x y : EndpointFiber F a} (h : x.fst = y.fst)
    (p : eqToIso (congrArg (fun D => (F.obj D).of) h) ≪≫ y.iso.hom.iso = x.iso.hom.iso) :
    F.map (eqToHom h) ≫ y.iso.hom = x.iso.hom := by
  apply Core.hom_ext
  rw [show (F.map (eqToHom h) ≫ y.iso.hom).iso.hom =
    (F.map (eqToHom h)).iso.hom ≫ y.iso.hom.iso.hom from rfl, coreMap_eqToHom_hom]
  exact congrArg Iso.hom p

/-- Send the checked diagram comparison and its native identification
equation to the original endpoint pullback. The right leg is constant. -/
private def endpointIsoOfDiagramEq {C A : Type*} [Groupoid C] [Category A]
    (F : C ⥤ A) (a : A) {x y : EndpointFiber F a} (h : x.fst = y.fst)
    (p : F.map (eqToHom h) ≫ y.iso.hom = x.iso.hom) : x ≅ y :=
  CategoricalPullback.mkIso (eqToIso h) (eqToIso (Subsingleton.elim _ _))
    (p.trans (Category.comp_id x.iso.hom).symm)

/-- Compose the original comparison with the two checked presentations of
its source. The two equality chains have the same endpoints. -/
private theorem chartSourcePaste {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X A Z : C} {Y M B W : D}
    (h₁ : Y = M) (h₂ : M = F.obj X) (h₃ : X = A) (h₄ : Y = B) (h₅ : B = F.obj A)
    (α : A ≅ Z) (δ : F.obj Z ≅ W) :
    eqToIso h₁ ≪≫ (eqToIso h₂ ≪≫ F.mapIso (eqToIso h₃ ≪≫ α) ≪≫ δ) =
      eqToIso h₄ ≪≫ (eqToIso h₅ ≪≫ F.mapIso α ≪≫ δ) := by
  simp only [Functor.mapIso_trans, eqToIso_map, ← Iso.trans_assoc, eqToIso_trans]

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U] [Algebra R S] [Algebra R U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

/-- The original full endpoint α on a coefficient-changed chart object
satisfies the endpoint-fiber equation for the exact original diagram
comparison and the normalized fixed endpoint. -/
theorem chartEndpointCoefficient_alpha (b : S →ₐ[R] U)
    (x : ChartPoint (R := R) (S := S) P Q same edge side a) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    let current := chartEndpointObjectEquiv (S := U) P Q same T edge side a
      (chartCoefficientPoint P Q same edge side a b x)
    let moved := (endpointCoefficientFunctor P Q same T edge side a b).obj
      (chartEndpointObjectEquiv (S := S) P Q same T edge side a x)
    (FinitePolynomialConditional.endpoint (R := U) P Q same T edge side).map
        (eqToHom (chartCoefficientPoint_originalDiagram P Q same T edge side a b x)) ≫ moved.iso.hom =
      current.iso.hom := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  rcases x with ⟨i, τ, f, z⟩
  let v := originalVertexFromShape P Q same i (selectedVertex Q edge side)
  let B := theoryFixedModel (P i) v a.of τ
  let z' := relativeCoefficientPoint (P i) v B.1 B.2 b f z
  let x : ChartPoint (R := R) (S := S) P Q same edge side a := ⟨i, τ, f, z⟩
  let current := chartEndpointObjectEquiv (S := U) P Q same T edge side a ⟨i, τ, b.comp f, z'⟩
  let original := chartEndpointObjectEquiv (S := S) P Q same T edge side a x
  let moved := (endpointCoefficientFunctor P Q same T edge side a b).obj original
  let E := FinitePolynomialConditional.endpoint (R := U) P Q same T edge side
  let F := totalFunctor b.toRingHom
  have hD : current.fst = moved.fst :=
    chartCoefficientPoint_originalDiagram P Q same T edge side a b x
  let h₁ := congrArg (fun d => (E.obj d).of) hD
  let h₂ := endpointCoefficientSourceEq P Q same T edge side (b.restrictScalars k) original.fst
  let h₃ := endpointObjectFormula (S := S) P Q same T edge side original.fst
  let h₄ := endpointObjectFormula (S := U) P Q same T edge side current.fst
  let α := theoryPointTotalIso (P i) v a.of τ f z
  let α' := theoryPointTotalIso (P i) v a.of τ (b.comp f) z'
  let δ := ((fixedAtTestCoefficientIso a b).hom).iso
  have source : original.iso.hom.iso = eqToIso h₃ ≪≫ α :=
    chartEndpointObjectEquiv_component_iso (S := S) P Q same T edge side a i τ f z
  have target : current.iso.hom.iso = eqToIso h₄ ≪≫ α' :=
    chartEndpointObjectEquiv_component_iso (S := U) P Q same T edge side a i τ (b.comp f) z'
  have transport : moved.iso.hom.iso = eqToIso h₂ ≪≫ F.mapIso (eqToIso h₃ ≪≫ α) ≪≫ δ := by
    have raw := coreIsoPaste F
      ((endpointCoefficientIso P Q same T edge side (b.restrictScalars k)).app original.fst)
      original.iso (fixedAtTestCoefficientIso a b) moved.iso
      (chartEndpointCoefficient_identification P Q same T edge side a b x)
    rw [raw, endpointCoefficientIso_at_object, source]
  letI : IsEmpty ((P i).theory v).signature.Rel := (P i).relationEmpty v
  letI : IsEmpty ((P i).theory v).signature.Partial := (P i).partialEmpty v
  let J := ι (polynomialTotalSemantics U) (diagramPolynomialTheory (P i) v)
  let h₅ := congrArg J.obj (congrArg
    (fun M => (⟨(P i).rank v, M⟩ : NaturalModels U ((P i).theory v)))
    (relativeCoefficientSourceSame (P i) v b f)).symm
  have lift : J.mapIso (theorySourceCoefficientIso (P i) v f b).symm = eqToIso h₅ :=
    mapSymmEqToIso J (congrArg
      (fun M => (⟨(P i).rank v, M⟩ : NaturalModels U ((P i).theory v)))
      (relativeCoefficientSourceSame (P i) v b f))
  have coefficient : α' = eqToIso h₅ ≪≫ F.mapIso α ≪≫ δ := by
    have whole := theoryPointTotalIso_coefficient (P i) v a.of τ f z b
    exact whole.trans (congrArg (fun j => j ≪≫ F.mapIso α ≪≫ δ) lift)
  have whole : eqToIso h₁ ≪≫ moved.iso.hom.iso = current.iso.hom.iso := by
    rw [transport, target, coefficient]
    exact chartSourcePaste F h₁ h₂ h₃ h₄ h₅ α δ
  exact coreEndpointHom_of_paste E (fixedAtTest (S := U) a)
    (x := current) (y := moved) hD whole

/-- Coefficient change on actual chart points commutes with their full
original endpoint object, keeping the fixed realization and the α equation. -/
def chartEndpointCoefficientObjectIso (b : S →ₐ[R] U)
    (x : ChartPoint (R := R) (S := S) P Q same edge side a) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    chartEndpointObjectEquiv (S := U) P Q same T edge side a
      (chartCoefficientPoint P Q same edge side a b x) ≅
      (endpointCoefficientFunctor P Q same T edge side a b).obj
        (chartEndpointObjectEquiv (S := S) P Q same T edge side a x) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  exact endpointIsoOfDiagramEq (FinitePolynomialConditional.endpoint (R := U) P Q same T edge side)
    (fixedAtTest (S := U) a)
    (chartCoefficientPoint_originalDiagram P Q same T edge side a b x)
    (chartEndpointCoefficient_alpha P Q same T edge side a b x)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
