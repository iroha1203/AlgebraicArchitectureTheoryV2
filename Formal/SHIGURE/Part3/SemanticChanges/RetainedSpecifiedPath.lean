import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedNerve
import Formal.SHIGURE.Part3.SemanticChanges.RetainedPathReadback

/-! # Evaluating the supported mixed comparison on specified tensor paths

## Implementation notes

For the supported target of Theorem 7.7 the path already lives in
the correct nerve. Use identity evaluation there. Converting the
target to a second raw record would require extra choices of witnesses.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization FixedRetained

open SHIGURE.ConstrainedChanges
section Evaluation
variable {I A B C D X : Type*} [Category* I]
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* X]
    {F : Pseudofunctor (LocallyDiscrete I) Cat}
    {G : Pseudofunctor (LocallyDiscrete I) Cat}
    {r : FamilyComparison F G} {a b : I} {k : a ⟶ b}
    {l : A ⥤ B} {m : B ⥤ D} {f : A ⥤ C} {g : C ⥤ D}
    {χ : l ⋙ m ≅ f ⋙ g} (d : RetainedFamilyDiagram r k l m f g χ)
    (n : ℕ) (e : X ⥤ ChangeNerveGroupoid A n)
    {T : X ⥤ ChangeNerveGroupoid C n} (evaluate : T ≅ e ⋙ changeNerveMap f n)

/-- The output of the specified path action already lies in the supported nerve.
Only the coefficient-first path needs an additional evaluation. -/
def ReadsSupportedPath
    (path : (e ⋙ changeNerveMap l n) ⋙ changeNerveMap m n ≅ T ⋙ changeNerveMap g n) : Prop :=
  d.ReadsPath (T := 𝟭 _) (E := e) n path
    (Functor.associator e (changeNerveMap l n) (changeNerveMap m n))
    (Functor.isoWhiskerRight evaluate (changeNerveMap g n) ≪≫
      Functor.associator e (changeNerveMap f n) (changeNerveMap g n))

/-- Theorem 7.7. The supported target is already evaluated. -/
private theorem read_identity {P Q : X ⥤ D} (u : P ≅ Q) :
    Functor.isoWhiskerRight u (𝟭 D) = u := rfl

/-- Theorem 7.7. Cancel the evaluation of the coefficient-first path. -/
private theorem path_paste :
    ReadsSupportedPath d n e evaluate
      (Functor.associator e (changeNerveMap l n) (changeNerveMap m n) ≪≫
        Functor.isoWhiskerLeft e (retainedNerveSquare l m f g χ n) ≪≫
        (Functor.associator e (changeNerveMap f n) (changeNerveMap g n)).symm ≪≫
        Functor.isoWhiskerRight evaluate.symm (changeNerveMap g n)) := by
  unfold ReadsSupportedPath
  apply RetainedFamilyDiagram.path_readback
  simp only [read_identity, ← Functor.isoWhiskerRight_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]

end Evaluation

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}
  (inside : U ≤ V)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)
  {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "fromRaw" n:max =>
  Equivalence.functor (rawPathsEquivalence A V names (@kept) (@treesV)
    (@keptRelations) (@keptPartials) R raw n)
local notation "pathEvaluation" n:max =>
  supportedCoefficientPaths_evaluation A V names (@kept) (@treesV)
    (@keptRelations) (@keptPartials) R raw b n

local notation "diagram" =>
  retainedSpecifiedDiagram A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw inside b
local notation "rawChi" n:max =>
  originalSupportedNestedPaths A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw b n

/-- Theorem 7.7. The specified mixed path comparison reads as the
native naturality cell, using the same evaluation as the ordinary case. -/
theorem originalSupportedNestedPaths_readback (n : ℕ) :
    ReadsSupportedPath diagram n (fromRaw n) (pathEvaluation n) (rawChi n) :=
  path_paste diagram n (fromRaw n) (pathEvaluation n)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
