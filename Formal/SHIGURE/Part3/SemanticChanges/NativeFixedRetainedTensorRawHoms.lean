import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # Independent ordinary retained Tensor primitive edges -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory Opposite TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident) (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

local notation "actual" => Total ident U names (@kept) (@trees) R D
local notation "theories" => restrictedTheoryFunctor ident U
local notation "pin[" i "]" => fixedReduct
  (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)) R
local notation "pull[" f "]" => pullback ident U names (@kept) (@trees) R D f

/-- The original translation, primitive linear H, and exact whole retained identity before fiber packaging. -/
def RetainedRawHom (X Y : actual) :=
  Σ f : X.base ⟶ Y.base,
    {H : IndexedPrimitiveMap theories R f X.fiber.val Y.fiber.val //
      NativeFixedReduct.Fixes (pin[X.base]) X.fiber ((pull[f]).obj Y.fiber) H.toModelHom}

/-- Recover every raw primitive family from the actual fixed state and every fixed state from a raw family. -/
def retainedRawHomEquiv (X Y : actual) : RetainedRawHom ident U names (@kept) (@trees) R D X Y ≃ (X ⟶ Y) where
  toFun H := ⟨H.1, ⟨H.2.val.toModelHom,
    (NativeFixedReduct.fixes_iff (pin[X.base]) X.fiber ((pull[H.1]).obj Y.fiber) _).1 H.2.property⟩⟩
  invFun H := ⟨H.base, ⟨IndexedPrimitiveMap.ofModelHom (E := theories) (v := H.base) H.fiber.val, by
    simpa only [IndexedPrimitiveMap.toModelHom_ofModelHom] using
      (NativeFixedReduct.fixes_iff (pin[X.base]) X.fiber ((pull[H.base]).obj Y.fiber)
        H.fiber.val).2 H.fiber.property⟩⟩
  left_inv H := by
    rcases H with ⟨f, h, fixed⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    exact IndexedPrimitiveMap.ofModelHom_toModelHom h
  right_inv H := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    simp only [eqToHom_refl, Category.comp_id]

/-- Every raw change records independent original fixed endpoints and its supported original translation. -/
structure RetainedRawChange where
  source : actual
  target : actual
  rawHom : RetainedRawHom ident U names (@kept) (@trees) R D source target

/-- The native raw change is the whole original ordinary retained arrow on these endpoints. -/
def retainedRawArrowEquiv : RetainedRawChange ident U names (@kept) (@trees) R D ≃ Arrow actual where
  toFun X := Arrow.mk (retainedRawHomEquiv ident U names (@kept) (@trees) R D X.source X.target X.rawHom)
  invFun X := ⟨X.left, X.right, (retainedRawHomEquiv ident U names (@kept) (@trees) R D X.left X.right).symm X.hom⟩
  left_inv X := by
    rcases X with ⟨S, T, H⟩
    change RetainedRawChange.mk S T
      ((retainedRawHomEquiv ident U names (@kept) (@trees) R D S T).symm
        (retainedRawHomEquiv ident U names (@kept) (@trees) R D S T H)) = _
    rw [Equiv.symm_apply_apply]
  right_inv X := by
    change Arrow.mk (retainedRawHomEquiv ident U names (@kept) (@trees) R D X.left X.right
      ((retainedRawHomEquiv ident U names (@kept) (@trees) R D X.left X.right).symm X.hom)) = X
    exact (congrArg Arrow.mk
      ((retainedRawHomEquiv ident U names (@kept) (@trees) R D X.left X.right).apply_symm_apply X.hom)).trans
        (Arrow.mk_eq X)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
