import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # Comparisons on the polynomial evaluation locus

In Construction 8.8 the allowed evaluations form a subset of a discrete value
groupoid. Every comparison between allowed objects therefore has a unique lift
through the evaluation pullback. On a polynomial chart, the equations and unit
conditions determine which objects occur. The original chart supplies their
comparison groups.
-/

universe u v w u₁ v₁ u₂ v₂ z

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

section Evaluated

variable {X : Type u} [Groupoid.{v} X] {V : Type w} (e : X ⥤ Discrete V) (U : Set V)

/-- Construction 8.8 selects the objects whose evaluated value lies in the given subset. -/
def Good : ObjectProperty X := fun x => (e.obj x).as ∈ U

/-- The first projection identifies the entire Hom set of the evaluated fiber
with the original comparisons. The unique second component transports membership. -/
def evaluatedHomEquiv (x y : EvaluatedFiber e U) : (x.fst ⟶ y.fst) ≃ (x ⟶ y) where
  toFun h :=
    { fst := h
      snd := eqToHom (congrArg Discrete.mk (Subtype.ext <|
        (Discrete.eq_of_hom x.iso.hom).symm.trans <|
          (Discrete.eq_of_hom (e.map h)).trans (Discrete.eq_of_hom y.iso.hom)))
      w := Subsingleton.elim _ _ }
  invFun h := h.fst
  left_inv _ := rfl
  right_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- The lift of an original comparison projects to that comparison. -/
@[simp] theorem evaluatedHomEquiv_fst (x y : EvaluatedFiber e U) (h : x.fst ⟶ y.fst) :
    (evaluatedHomEquiv e U x y h).fst = h := rfl

/-- Recover the original comparison from any arrow in the evaluated fiber. -/
@[simp] theorem evaluatedHomEquiv_symm_apply (x y : EvaluatedFiber e U) (h : x ⟶ y) :
    (evaluatedHomEquiv e U x y).symm h = h.fst := rfl

/-- Supply the canonical membership witness at each good object in Construction 8.8. -/
def includeGoodEvaluation : (Good e U).FullSubcategory ⥤ EvaluatedFiber e U where
  obj x := ⟨x.obj, ⟨⟨(e.obj x.obj).as, x.property⟩⟩, Iso.refl _⟩
  map h := evaluatedHomEquiv e U _ _ h.hom
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- The evaluation gluing identifies the original value with an allowed value. -/
def forgetEvaluationWitness : EvaluatedFiber e U ⥤ (Good e U).FullSubcategory where
  obj x := ⟨x.fst, by
    change (e.obj x.fst).as ∈ U
    rw [Discrete.eq_of_hom x.iso.hom]
    exact x.snd.as.property⟩
  map h := ObjectProperty.homMk h.fst

/-- The full subgroupoid of good objects presents the evaluated two-fiber product
of Construction 8.8. Both directions preserve the original comparisons. -/
def evaluatedFullSubcategoryEquivalence :
    (Good e U).FullSubcategory ≌ EvaluatedFiber e U where
  functor := includeGoodEvaluation e U
  inverse := forgetEvaluationWitness e U
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso (Iso.refl _)
      (eqToIso (congrArg Discrete.mk (Subtype.ext (Discrete.eq_of_hom x.iso.hom))))
      (Subsingleton.elim _ _)) (by
        intro x y h
        apply CategoricalPullback.hom_ext
        · change h.fst ≫ 𝟙 _ = 𝟙 _ ≫ h.fst
          simp
        · apply Subsingleton.elim)
  functor_unitIso_comp x := CategoricalPullback.hom_ext (Category.id_comp _) (Subsingleton.elim _ _)

/-- The chosen value witness lies over the given good object. -/
@[simp] theorem evaluatedFullSubcategoryEquivalence_obj_fst
    (x : (Good e U).FullSubcategory) :
    ((evaluatedFullSubcategoryEquivalence e U).functor.obj x).fst = x.obj := rfl

/-- The forward equivalence sends each original comparison to its unique lift. -/
@[simp] theorem evaluatedFullSubcategoryEquivalence_map_fst
    {x y : (Good e U).FullSubcategory} (h : x ⟶ y) :
    ((evaluatedFullSubcategoryEquivalence e U).functor.map h).fst = h.hom := rfl

/-- The inverse functor recovers the original first component on every arrow. -/
@[simp] theorem evaluatedFullSubcategoryEquivalence_inverse_map_hom
    {x y : EvaluatedFiber e U} (h : x ⟶ y) :
    ((evaluatedFullSubcategoryEquivalence e U).inverse.map h).hom = h.fst := rfl

end Evaluated

namespace PolynomialEvaluationChart

variable {k : Type u} [CommRing k] {S : Type u} [CommRing S] [Algebra k S]
  {n q r s t : ℕ}
  (b : Fin r → MvPolynomial (Fin n) k) (v : Fin q → MvPolynomial (Fin n) k)
  (f : Fin s → MvPolynomial (Fin q) k) (g : Fin t → MvPolynomial (Fin q) k)

/-- The original coordinate arrays satisfying the endpoint chart's base equations. -/
abbrev BasePoint (S : Type u) [CommRing S] [Algebra k S] :=
  {x : Fin n → S // ∀ i, MvPolynomial.aeval x (b i) = 0}

/-- Value map for Construction 8.8. Evaluating the chosen polynomials on the original base point
supplies the vector tested for membership in the allowed subset. -/
def evaluationVector (x : BasePoint b S) : Fin q → S :=
  fun j => MvPolynomial.aeval x.val (v j)

/-- The allowed polynomial values, cut out by vanishing and invertibility. -/
def valueLocus (S : Type u) [CommRing S] [Algebra k S] : Set (Fin q → S) :=
  fun y => (∀ i, MvPolynomial.aeval y (f i) = 0) ∧ ∀ j, IsUnit (MvPolynomial.aeval y (g j))

/-- Forget the additional conditions and retain the original chart coordinates. -/
def basePointOf (x : (pullback b v f g).Point (R := S)) : BasePoint b S :=
  ⟨x.val, ((pullback_pointCondition b v f g x.val).mp x.property).1⟩

variable [Groupoid.{w} (BasePoint b S)]

/-- On the polynomial locus every comparison is inherited from the original chart. -/
abbrev ChartPointGroupoid := InducedCategory (BasePoint b S) (basePointOf (S := S) b v f g)

/-- Polynomial evaluation on a chart whose original arrows preserve evaluated values. -/
def chartEvaluation
    (invariant : ∀ {x y : BasePoint b S}, (x ⟶ y) → evaluationVector b v x = evaluationVector b v y) :
    BasePoint b S ⥤ Discrete (Fin q → S) where
  obj x := Discrete.mk (evaluationVector b v x)
  map h := eqToHom (congrArg Discrete.mk (invariant h))

/-- The chart functor reads its object values by polynomial evaluation. -/
@[simp] theorem chartEvaluation_value
    (invariant : ∀ {x y : BasePoint b S}, (x ⟶ y) → evaluationVector b v x = evaluationVector b v y)
    (x : BasePoint b S) :
    ((chartEvaluation b v invariant).obj x).as = evaluationVector b v x := rfl

/-- Each original arrow maps to the equality of its evaluated polynomial vectors. -/
theorem chartEvaluation_map
    (invariant : ∀ {x y : BasePoint b S}, (x ⟶ y) → evaluationVector b v x = evaluationVector b v y)
    {x y : BasePoint b S} (h : x ⟶ y) :
    (chartEvaluation b v invariant).map h = eqToHom (congrArg Discrete.mk (invariant h)) := rfl

variable (e : BasePoint b S ⥤ Discrete (Fin q → S))
  (formula : ∀ x, (e.obj x).as = evaluationVector b v x)

/-- Substitution identifies coordinate solutions with the good original objects. -/
def goodPointEquiv :
    (pullback b v f g).Point (R := S) ≃ (Good e (valueLocus f g S)).FullSubcategory where
  toFun x := ⟨basePointOf b v f g x, by
    change (e.obj (basePointOf b v f g x)).as ∈ valueLocus f g S
    rw [formula]
    exact ((pullback_pointCondition b v f g x.val).mp x.property).2⟩
  invFun x := ⟨x.obj.val, (pullback_pointCondition b v f g x.obj.val).mpr ⟨x.obj.property, by
    have h := x.property
    change (e.obj x.obj).as ∈ valueLocus f g S at h
    rw [formula] at h
    exact h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Any point representation by coordinates carries the original chart's comparisons.
The object bijection and the identity maps on original comparisons give the equivalence. -/
private def presentedGoodEquivalence {T : Type z} (coords : T ≃ (pullback b v f g).Point (R := S)) :
    InducedCategory (BasePoint b S) (fun a => basePointOf b v f g (coords a)) ≌
      (Good e (valueLocus f g S)).FullSubcategory := by
  let E := coords.trans (goodPointEquiv b v f g e formula)
  let F : InducedCategory (BasePoint b S) (fun a => basePointOf b v f g (coords a)) ⥤
      (Good e (valueLocus f g S)).FullSubcategory :=
    { obj := E
      map := fun h => ObjectProperty.homMk h.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let ff : F.FullyFaithful :=
    { preimage := fun h => InducedCategory.homMk h.hom
      map_preimage := fun _ => rfl
      preimage_map := fun _ => rfl }
  letI : F.IsEquivalence :=
    { full := ff.full
      faithful := ff.faithful
      essSurj := ⟨fun x => ⟨E.symm x, ⟨eqToIso (E.apply_symm_apply x)⟩⟩⟩ }
  exact F.asEquivalence

/-- The polynomial conditions present the evaluated fiber with every original comparison. -/
def conditionalPointGroupoidEquivalence :
    ChartPointGroupoid (S := S) b v f g ≌ EvaluatedFiber e (valueLocus f g S) :=
  (presentedGoodEquivalence b v f g e formula (Equiv.refl _)).trans
    (evaluatedFullSubcategoryEquivalence e _)

/-- The original chart point underlying a conditional solution has its given coordinate tuple. -/
@[simp] theorem conditionalPointGroupoidEquivalence_obj_fst
    (x : ChartPointGroupoid (S := S) b v f g) :
    ((conditionalPointGroupoidEquivalence b v f g e formula).functor.obj x).fst =
      basePointOf b v f g x := rfl

/-- The comparison of any two polynomial solutions projects to its original chart arrow. -/
@[simp] theorem conditionalPointGroupoidEquivalence_map_fst
    {x y : ChartPointGroupoid (S := S) b v f g} (h : x ⟶ y) :
    ((conditionalPointGroupoidEquivalence b v f g e formula).functor.map h).fst = h.hom := rfl

/-- Test-algebra homomorphisms present the same comparison groupoid via their coordinate tuples. -/
def coordinateRingConditionalEquivalence :
    InducedCategory (BasePoint b S) (fun a =>
      basePointOf b v f g ((pullback b v f g).pointEquiv (R := S) a)) ≌
      EvaluatedFiber e (valueLocus f g S) :=
  (presentedGoodEquivalence b v f g e formula (pullback b v f g).pointEquiv).trans
    (evaluatedFullSubcategoryEquivalence e _)

/-- Relative scheme test points carry the chart comparisons of their global-section coordinates. -/
def schemePointConditionalEquivalence
    (T : Over (Scheme.Spec.obj (Opposite.op (CommRingCat.of k)))) :
    letI := SHIGURE.globalSectionsAlgebra T
    let S' := Γ(T.left, ⊤)
    ∀ [Groupoid.{w} (BasePoint b S')] (ev : BasePoint b S' ⥤ Discrete (Fin q → S'))
      (_formula : ∀ x, (ev.obj x).as = evaluationVector b v x),
      InducedCategory (BasePoint b S') (fun a =>
        basePointOf b v f g ((pullback b v f g).schemePointEquiv T a)) ≌
        EvaluatedFiber ev (valueLocus f g S') := by
  letI := SHIGURE.globalSectionsAlgebra T
  dsimp only
  intro _ ev value
  exact (presentedGoodEquivalence b v f g ev value ((pullback b v f g).schemePointEquiv T)).trans
    (evaluatedFullSubcategoryEquivalence ev _)

variable {C : Type u₁} [Groupoid.{v₁} C] {M : Type u₂} [Category.{v₂} M]
  {endpoint : C ⥤ M} {a : M} (original : BasePoint b S ≌ EndpointFiber endpoint a)
  (semanticEval : EndpointFiber endpoint a ⥤ Discrete (Fin q → S))
  (value : ∀ x, (semanticEval.obj (original.functor.obj x)).as = evaluationVector b v x)

/-- The unconditioned endpoint presentation and its polynomial value formula induce the
comparison-preserving presentation of Equation (8.1) on the conditional chart. -/
def polynomialConditionalEndpointEquivalence :
    ChartPointGroupoid (S := S) b v f g ≌ ConditionalFiber endpoint a semanticEval (valueLocus f g S) :=
  (conditionalPointGroupoidEquivalence b v f g (original.functor ⋙ semanticEval) value).trans
    (evaluatedPresentation original semanticEval _)

/-- On first components the semantic comparison is exactly the original endpoint-chart map. -/
@[simp] theorem polynomialConditionalEndpointEquivalence_map_fst
    {x y : ChartPointGroupoid (S := S) b v f g} (h : x ⟶ y) :
    ((polynomialConditionalEndpointEquivalence b v f g original semanticEval value).functor.map h).fst =
      original.functor.map h.hom := rfl

end PolynomialEvaluationChart

end

end SHIGURE.ConstrainedChanges
