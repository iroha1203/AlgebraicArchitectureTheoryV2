import Formal.SHIGURE.Part3.SemanticChanges.OriginalStageEquations
import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorPrimitiveSpans
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheorySemantics

/-!
# Original stage equations for specified-domain tensor programs

At fixed coefficients each written total or quantity program is the typed
tensor expression in the specified substitution. Named relation and domain
tests use the target submodules. All the readings are defined from the written
substitution and target model. Their comparison with the model pullback then
identifies the six equations for each original family of carrier maps.

## Implementation notes

The relation and guard readings pull back the actual target sieve along the
ordered input comparison. The partial value follows that comparison, the
target head and the output transport. Linear lifts into a comap submodule
give the entire generalized graph, which pure tensor tests alone would not
determine. The typed expression language includes zero, sums and scalar
multiplication. An additional correspondence of syntaxes is needed to
compare a Part I term with an expression in that language.
-/

open CategoryTheory

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal

open ProgramTerm ActualPrimitivePredicate OriginalProgram
open TensorRealization

variable {R : Type u} [CommRing R] {S T : Signature.{u}}
variable (i : SpecifiedDomainSubstitution R S T) (B : TensorDomainStructure R T)

/-- The tensor module on the declared source positions after reindexing the carriers. -/
private abbrev SourceInput (Γ : List S.SortType) :=
  ModuleCat.of R (InputTensor R (B.carrier ∘ i.onSort) Γ)

/-- Reindex the ordered source positions and apply the independently written tensor expression. -/
private def program (Γ : List S.SortType) (s : S.SortType)
    (e : TensorExpression R T (.arguments (Γ.map i.onSort)) (.sort (i.onSort s))) :
    SourceInput i B Γ ⟶ B.carrier (i.onSort s) :=
  ModuleCat.ofHom (renamedArgumentsEquiv (S := S) B.toTensorStructure i.onSort Γ).toLinearMap ≫
    ModuleCat.ofHom (e.eval B.toTensorStructure)

/-- Use the representative's own ordered input-profile equality. -/
private def inputComparison {Γ : List S.SortType} {Δ : List T.SortType} (h : Γ.map i.onSort = Δ) :
    SourceInput i B Γ ⟶ (TensorShape.arguments Δ).module B.toTensorStructure :=
  ModuleCat.ofHom (domainInputs (S := S) B.toTensorStructure i.onSort Γ Δ h).toLinearMap

/-- The written partial name supplies the target profile for the input comparison. -/
private abbrev partialInput (p : S.Partial) :=
  inputComparison i B (i.partialInputs p)

/-- Transport the output of the written partial name to the reindexed source sort. -/
private def partialOutput (p : S.Partial) :
    B.carrier (T.partialArity (i.partialOp p)).output ⟶ B.carrier (i.onSort (S.partialArity p).output) :=
  (eqToIso (congrArg B.carrier (i.partialOutput p).symm)).hom

/-- Read the actual typed expressions and specified names on the source input modules. -/
def stages : PrimitiveStageData (TensorDomainStructure.rule R S) (B.carrier ∘ i.onSort) where
  total f := StageValue.ofTotal (program i B _ _ (i.total f))
  quantity q := StageValue.ofTotal (program i B _ _ (i.quantity q))
  relation j :=
    (StageValue.monoSieve (actualPredicate (TensorDomainStructure.rule R T) B
      (.relation (i.relation j)))).pullback (inputComparison i B (i.relationInputs j))
  guard p :=
    (StageValue.monoSieve (actualPredicate (TensorDomainStructure.rule R T) B
      (.domain (i.partialOp p)))).pullback (partialInput i B p)
  partialOp p := (StageValue.ofTotal (partialInput i B p)).comp
    ((StageValue.ofAmbient (actualHead (TensorDomainStructure.rule R T) B
      (.partialOp (i.partialOp p)))).comp (StageValue.ofTotal (partialOutput i B p)))

section Comap

variable {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- The input map restricted from the comap submodule into the target submodule. -/
private def comapFactor (d : X →ₗ[R] Y) (P : Submodule R Y) : P.comap d →ₗ[R] P :=
  (d.comp (P.comap d).subtype).codRestrict P (fun x => x.property)

/-- Pull a lift back to the comap while keeping any condition on its target value. -/
private theorem lift_comap_iff (d : X →ₗ[R] Y) (P : Submodule R Y)
    (x : Z →ₗ[R] X) (accepts : (Z →ₗ[R] P) → Prop) :
    (∃ k : Z →ₗ[R] P, P.subtype.comp k = d.comp x ∧ accepts k) ↔
      ∃ l : Z →ₗ[R] P.comap d, (P.comap d).subtype.comp l = x ∧
        accepts ((comapFactor d P).comp l) := by
  constructor
  · rintro ⟨k, hk, hval⟩
    let l : Z →ₗ[R] P.comap d := x.codRestrict (P.comap d) (fun z => by
      change d (x z) ∈ P
      have h : (k z : Y) = d (x z) := DFunLike.congr_fun hk z
      exact h ▸ (k z).property)
    have h : (comapFactor d P).comp l = k :=
      LinearMap.ext fun z => Subtype.ext (DFunLike.congr_fun hk z).symm
    refine ⟨l, LinearMap.ext (fun _ => rfl), ?_⟩
    rw [h]
    exact hval
  · rintro ⟨l, hl, hval⟩
    refine ⟨(comapFactor d P).comp l, LinearMap.ext (fun z => ?_), hval⟩
    exact congrArg (fun w : X => d w) (DFunLike.congr_fun hl z)

/-- The relation case of comap factorization carries no additional value equation. -/
private theorem factors_comap_iff (d : X →ₗ[R] Y) (P : Submodule R Y) (x : Z →ₗ[R] X) :
    (∃ k : Z →ₗ[R] P, P.subtype.comp k = d.comp x) ↔
      ∃ l : Z →ₗ[R] P.comap d, (P.comap d).subtype.comp l = x := by
  simpa only [and_true] using lift_comap_iff d P x (fun _ => True)

end Comap

variable {Z : ModuleCat.{u} R}

/-- A stage lies in a translated relation precisely by factoring into the pullback submodule. -/
private theorem relation_computes (j : S.Rel) (x : Z ⟶ SourceInput i B (S.relInputs j)) :
    (stages i B).relation j x ↔
      Factors x ((TensorDomainStructure.rule R S).relation (domainStructure i B) j) := by
  let d := inputComparison i B (i.relationInputs j)
  change Factors (x ≫ d) (actualPredicate (TensorDomainStructure.rule R T) B
      (.relation (i.relation j))) ↔
    Factors x (actualPredicate (TensorDomainStructure.rule R S) (domainStructure i B) (.relation j))
  exact (SpecifiedTensor.actualRelation_factors_iff B (i.relation j) (x ≫ d)).trans
    ((factors_comap_iff d.hom (B.rel (i.relation j)) x.hom).trans
      (SpecifiedTensor.actualRelation_factors_iff (domainStructure i B) j x).symm)

/-- The translated partial graph uses a single target lift with its transported linear value. -/
private theorem partial_holds_iff (p : S.Partial)
    (x : Z ⟶ SourceInput i B (S.partialArity p).inputs)
    (y : Z ⟶ B.carrier (i.onSort (S.partialArity p).output)) :
    ((stages i B).partialOp p).holds x y ↔
      ∃ k : Z →ₗ[R] B.dom (i.partialOp p),
        (B.dom (i.partialOp p)).subtype.comp k = (partialInput i B p).hom.comp x.hom ∧
        (partialOutput i B p).hom.comp ((B.partialValue (i.partialOp p)).comp k) = y.hom := by
  change (∃ z, x ≫ partialInput i B p = z ∧ ∃ w,
    (StageValue.ofAmbient (actualHead (TensorDomainStructure.rule R T) B
      (.partialOp (i.partialOp p)))).holds z w ∧ w ≫ partialOutput i B p = y) ↔ _
  constructor
  · rintro ⟨z, rfl, w, hw, rfl⟩
    obtain ⟨k, hk, hv⟩ := (SpecifiedTensor.actualPartial_holds_iff B (i.partialOp p) _ w).mp hw
    exact ⟨k, hk, congrArg (fun v => (partialOutput i B p).hom.comp v) hv⟩
  · rintro ⟨k, hk, hv⟩
    let w := ModuleCat.ofHom ((B.partialValue (i.partialOp p)).comp k)
    exact ⟨x ≫ partialInput i B p, rfl, w,
      (SpecifiedTensor.actualPartial_holds_iff B (i.partialOp p) _ w).mpr ⟨k, hk, rfl⟩,
      ModuleCat.hom_ext hv⟩

/-- Displaying the source guard as the comap represents the translated partial graph at every stage. -/
private theorem partial_computes (p : S.Partial)
    (x : Z ⟶ SourceInput i B (S.partialArity p).inputs)
    (y : Z ⟶ B.carrier (i.onSort (S.partialArity p).output)) :
    ((stages i B).partialOp p).holds x y ↔
      StageGraph ((TensorDomainStructure.rule R S).domain (domainStructure i B) p)
        ((TensorDomainStructure.rule R S).partialValue (domainStructure i B) p) x y := by
  let d := (partialInput i B p).hom
  let P := B.dom (i.partialOp p)
  let v := (partialOutput i B p).hom.comp (B.partialValue (i.partialOp p))
  have named := SpecifiedTensor.actualPartial_holds_iff (domainStructure i B) p x y
  change _ ↔ (∃ l : Z →ₗ[R] P.comap d, (P.comap d).subtype.comp l = x.hom ∧
    v.comp ((comapFactor d P).comp l) = y.hom) at named
  exact (partial_holds_iff i B p x y).trans
    ((lift_comap_iff d P x.hom (fun k => v.comp k = y.hom)).trans named.symm)

/-- The independently evaluated stages compute the primitive diagram of the actual model pullback. -/
theorem computes :
    (stages i B).Computes
      (primitiveAt (TensorDomainStructure.rule R S) (domainStructure i B)) where
  total f := by
    change 𝟙 _ ≫ program i B _ _ (i.total f) = (TensorDomainStructure.rule R S).total (domainStructure i B) f
    rw [Category.id_comp]
    apply ModuleCat.hom_ext
    have h := eval_substitution i.toSubstitution B.toTensorStructure
      (TensorExpression.total (R := R) (sig := S) f)
    change LinearMap.id.comp _ = _ at h
    rw [LinearMap.id_comp] at h
    exact h.symm
  quantity q := by
    change 𝟙 _ ≫ program i B _ _ (i.quantity q) =
      (TensorDomainStructure.rule R S).quantity (domainStructure i B) q
    rw [Category.id_comp]
    apply ModuleCat.hom_ext
    have h := eval_substitution i.toSubstitution B.toTensorStructure
      (TensorExpression.quantity (R := R) (sig := S) q)
    change LinearMap.id.comp _ = _ at h
    rw [LinearMap.id_comp] at h
    exact h.symm
  relation j _ x := relation_computes i B j x
  partialOp p _ x y := partial_computes i B p x y

/-- The original guard holds precisely at the stages where the written partial head has a value. -/
theorem guards (p : S.Partial) :
    (stages i B).guard p = ((stages i B).partialOp p).domain := by
  apply Sieve.ext
  intro Z x
  change Factors (x ≫ partialInput i B p)
      (actualPredicate (TensorDomainStructure.rule R T) B (.domain (i.partialOp p))) ↔
    ∃ y, ((stages i B).partialOp p).holds x y
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (SpecifiedTensor.actualDomain_factors_iff B (i.partialOp p) _).mp hx
    let y := ModuleCat.ofHom ((partialOutput i B p).hom.comp ((B.partialValue (i.partialOp p)).comp k))
    exact ⟨y, (partial_holds_iff i B p x y).mpr ⟨k, hk, rfl⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk, _⟩ := (partial_holds_iff i B p x y).mp hy
    exact (SpecifiedTensor.actualDomain_factors_iff B (i.partialOp p) _).mpr ⟨k, hk⟩

/-- On each family of linear maps with the prescribed fixed components, the six
written equations are exactly preservation into the specified tensor pullback. -/
theorem sixEquations_iff_preserves (A : TensorDomainStructure R S)
    (H : ∀ s, A.carrier s ⟶ B.carrier (i.onSort s)) {Name : Type*}
    (fixedSort : Name → S.SortType)
    (fixedValue : ∀ j, A.carrier (fixedSort j) ⟶ B.carrier (i.onSort (fixedSort j)))
    (named : ∀ j, H (fixedSort j) = fixedValue j) :
    (stages i B).SixEquations (primitiveAt (TensorDomainStructure.rule R S) A)
      H fixedSort fixedValue ↔
    (TensorDomainStructure.rule R S).Preserves (A := A) (B := domainStructure i B) H := by
  simpa only [eqToHom_refl, Category.comp_id] using (stages i B).sixEquations_iff_preserves
    (A := A) (B := domainStructure i B) rfl H fixedSort fixedValue named (computes i B) (guards i B)

end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal
