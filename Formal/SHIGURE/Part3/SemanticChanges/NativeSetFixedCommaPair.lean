import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContext
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCoreEquivalence

/-! # 構成7.5と定理7.6。一つの解釈だけを指定した任意の支持付き文脈対

## Implementation notes

比較表示の制限に理論圏全体の文脈族への延長を要求せず、
両端の包含と代表の二つの支持から元のモデルの正方形を作る。固定語彙 K の
三角形だけを仮定し、比較射に関する正方形はモデルの制限から導く。
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair

open CategoryTheory SetTheory DeclarationContext NativeSetTotalConsumers LiteralMixed

variable {K : Signature.{u}} {P Q : PrimitivePresentation.{u}}
  {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}

/-- Construction 7.5 pair constructor. Support gives the restricted representative and the shared
naming triangle places its class in the fixed theory category. -/
def arrowOfPair (a : Subsignature K (Selected.signature U)) (b : Subsignature K (Selected.signature V))
    (s : RepresentativeSupported I U V)
    (kept : a.val.ambientHom ≫ Theory.ofInterpretation s.restrictedInterpretation = b.val.ambientHom) :
    (⟨Selected.theory U, a⟩ : ClosedFixedTheory K) ⟶ ⟨Selected.theory V, b⟩ :=
  ClosedFixedTheory.Hom.mk (Theory.ofInterpretation s.restrictedInterpretation) kept

variable (D : Structure K) (u₀ : U ≤ U') (u₁ : V ≤ V')
  (a : Subsignature K (Selected.signature U)) (b : Subsignature K (Selected.signature V))
  (s : RepresentativeSupported I U V) (t : RepresentativeSupported I U' V')
  (small : a.val.ambientHom ≫ Theory.ofInterpretation s.restrictedInterpretation = b.val.ambientHom)
  (large : (retainedContextNames u₀ a).val.ambientHom ≫ Theory.ofInterpretation t.restrictedInterpretation =
    (retainedContextNames u₁ b).val.ambientHom)

local notation "f₀" => arrowOfPair a b s small
local notation "f₁" => arrowOfPair (retainedContextNames u₀ a) (retainedContextNames u₁ b) t large
local notation "L₀" => retainedContextFixedRestriction u₀ a D
local notation "L₁" => retainedContextFixedRestriction u₁ b D

/-- Theorem 7.6 Set helper. The reduct equality is proof data, so the two restriction functors can
be compared on ordinary models and maps. -/
private theorem forget_injective {C : Type*} [Category* C] {T : Theory.{u}}
    {n : Subsignature K T.signature} {D : Structure K}
    {F G : C ⥤ FixedModel T n D} (same : F ⋙ FixedModel.forget = G ⋙ FixedModel.forget) : F = G := by
  have ext {A B : FixedModel T n D} (e : A.model = B.model) : A = B := by
    cases A
    cases B
    cases e
    rfl
  refine CategoryTheory.Functor.ext (fun A => ext (Functor.congr_obj same A)) ?_
  intro A B f
  apply (FixedModel.forget (T := T) (names := n) (data := D)).map_injective
  simpa only [Functor.map_comp, eqToHom_map] using Functor.congr_hom same f

/-- Theorem 7.6 pair square. Compare the same representative at two supported context pairs after
forgetting the common fixed reduct. -/
theorem pair_square :
    ClosedFixedTheory.pullback D f₁ ⋙ L₀ = L₁ ⋙ ClosedFixedTheory.pullback D f₀ := by
  apply forget_injective
  let p := t.restrictedInterpretation.pullback
  let q := s.restrictedInterpretation.pullback
  let r := Selected.modelRestriction u₀
  let w := Selected.modelRestriction u₁
  have sq : p ⋙ r = w ⋙ q :=
    model_context_square u₀ u₁ t.restrictedInterpretation s.restrictedInterpretation
      (s.nested_sort_square t u₀ u₁) (s.nested_formula_square t u₀ u₁)
  calc
    _ = FixedModel.forget ⋙ (p ⋙ r) := by
      rw [Functor.assoc, retainedContextFixedRestriction_forget, ← Functor.assoc,
        ClosedFixedTheory.pullback_forget, Functor.assoc]
      rfl
    _ = FixedModel.forget ⋙ (w ⋙ q) := congrArg (fun F => FixedModel.forget ⋙ F) sq
    _ = _ := by
      rw [Functor.assoc, ClosedFixedTheory.pullback_forget]
      change FixedModel.forget ⋙ (w ⋙ q) = L₁ ⋙ (FixedModel.forget ⋙ q)
      rw [← Functor.assoc, ← Functor.assoc, retainedContextFixedRestriction_forget]

/-- Theorem 7.6 pair transport. The pullback square for the two inclusions aligns the restricted
state target and transports all comma comparisons. -/
def pairTransport :
    Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D f₁)) ⥤
      Core (FixedPrimitiveChange.NativeComma (ClosedFixedTheory.pullback D f₀)) :=
  FixedPrimitiveChange.nativeTransport L₀ L₁ (eqToIso (pair_square D u₀ u₁ a b s t small large))

local notation "T₀₁" => pairTransport D u₀ u₁ a b s t small large

/-- Theorem 7.6 pair restriction. Reconstruct the mixed model from the restricted comma data using
only the chosen interpretation and its supported pairs. -/
def pairRestriction :
    Core (ComparisonFixedModel f₁ D) ⥤ Core (ComparisonFixedModel f₀ D) :=
  FixedPrimitiveChange.presentTransport (comparisonCoreEquivalence f₁ D) (comparisonCoreEquivalence f₀ D) T₀₁

/-- Theorem 7.6 pair evaluation. The counit for the smaller pair compares evaluation before and
after the two endpoint restrictions. -/
def pairEvaluation :
    pairRestriction D u₀ u₁ a b s t small large ⋙ (comparisonCoreEquivalence f₀ D).functor ≅
      (comparisonCoreEquivalence f₁ D).functor ⋙ T₀₁ :=
  FixedPrimitiveChange.presentTransportEvaluation (comparisonCoreEquivalence f₁ D) (comparisonCoreEquivalence f₀ D) T₀₁

end SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair
