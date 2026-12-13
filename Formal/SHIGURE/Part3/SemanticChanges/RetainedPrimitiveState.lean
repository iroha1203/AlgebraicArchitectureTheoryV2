import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawHoms
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaEndpointFiber

/-! # 定理7.6–7.7 の通常 Tensor の支持付き固定解釈

実際の全体圏で使う原始写像族を、指定された解釈ごとに分けて評価する。
対象には代表の導出木を付け加えず、各理論で異なり得る共有逆像を用いる。

## Implementation notes

全体圏の射の最初の成分 f を固定して、残りの成分をそのまま使う。
各理論が選んだ文脈によって共有部分の逆像が変わるため、全理論で一つの
共有逆像を選ぶと許容される文脈を失う。retainedStateEquiv_total が全体圏への復元を与える。
-/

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

local notation "pin[" i "]" => fixedReduct
  (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)) R
local notation "pback[" f "]" => pullback ident U names (@kept) (@trees) R D f
local notation "theories" => restrictedTheoryFunctor ident U
local notation "actual" => Total ident U names (@kept) (@trees) R D

/-- Construction 7.5 retained states. At a chosen index arrow, require the indexed primitive family
to fix the shared preimage of the source context. -/
def retainedState {i l : J} (f : i ⟶ l) (X : Models ident U names R D i) (Y : Models ident U names R D l) :=
  {H : IndexedPrimitiveMap theories R f X.val Y.val //
    NativeFixedReduct.Fixes (pin[i]) X ((pback[f]).obj Y) H.toModelHom}

local notation "states[" f "]" => retainedState ident U names (@kept) (@trees) R D f

/-- Theorem 7.6 fixed Hom equivalence. The shared reduct criterion converts primitive preservation
into the full set of maps to the supported pullback. -/
def retainedStateEquiv {i l : J} (f : i ⟶ l)
    (X : Models ident U names R D i) (Y : Models ident U names R D l) :
    states[f] X Y ≃ (X ⟶ (pback[f]).obj Y) where
  toFun H := ⟨H.val.toModelHom,
    (NativeFixedReduct.fixes_iff (pin[i]) X ((pback[f]).obj Y) _).1 H.property⟩
  invFun H := ⟨IndexedPrimitiveMap.ofModelHom (E := theories) (v := f) H.val, by
    simpa only [IndexedPrimitiveMap.toModelHom_ofModelHom] using
      (NativeFixedReduct.fixes_iff (pin[i]) X ((pback[f]).obj Y) H.val).2 H.property⟩
  left_inv H := Subtype.ext (IndexedPrimitiveMap.ofModelHom_toModelHom H.val)
  right_inv H := Subtype.ext
    (IndexedPrimitiveMap.toModelHom_ofModelHom (E := theories) (v := f) (A := X.val) (B := Y.val) H.val)

local notation "readState[" f "]" => retainedStateEquiv ident U names (@kept) (@trees) R D f

/-- Theorem 7.6 total readout rule. Pairing the chosen index arrow with the fixed Hom correspondence
computes the same arrow as total primitive evaluation. -/
theorem retainedStateEquiv_total {i l : J} (f : i ⟶ l)
    (X : Models ident U names R D i) (Y : Models ident U names R D l) (H : states[f] X Y) :
    retainedRawHomEquiv ident U names (@kept) (@trees) R D ⟨i, X⟩ ⟨l, Y⟩ ⟨f, H⟩ =
      (⟨f, readState[f] X Y H⟩ : (⟨i, X⟩ : actual) ⟶ ⟨l, Y⟩) := rfl

/-- Theorem 7.6 comparison equivalence. Use the supported pullback and state correspondence to
recover all commuting endpoint pairs over one interpretation. -/
def retainedStateComparison {i l : J} (f : i ⟶ l) :=
  FixedPrimitiveChange.comparisonEquivalence (F := pback[f]) (readState[f])

/-- Theorem 7.6 strict fiber construction. Fix both independently supplied models by equality in the
comparison presentation to recover the supported Hom. -/
def retainedStateStrict {i l : J} (f : i ⟶ l)
    (X : Models ident U names R D i) (Y : Models ident U names R D l) :=
  FixedPrimitiveChange.strictEndpointEquivalence (F := pback[f]) (readState[f]) X Y

/-- Theorem 7.7 typing helper. Postcomposition with transport along the target equality lets carrier
calculations ignore a change in the displayed codomain. -/
private theorem retypeState {i : J} {X Y Z : Models ident U names R D i}
    (h : X ⟶ Y) (p : Y = Z) (s : (U.val i).selected.signature.SortType) :
    HEq ((h ≫ eqToHom p).val.hom.onSort s) (h.val.hom.onSort s) := by
  subst Z
  rw [eqToHom_refl, Category.comp_id]

/-- Theorem 7.7 identity rule. The supported row's identity constraint accounts for the target
transport, leaving the identity linear map at each retained sort. -/
theorem retainedStateIdentity_onSort {i : J} (X : Models ident U names R D i)
    (s : (U.val i).selected.signature.SortType) :
    HEq ((totalState (Functor.toPseudoFunctor' (rows ident U names (@kept) (@trees) R D))
      (𝟙 (⟨i, X⟩ : actual))).val.hom.onSort s)
      (LinearMap.id : X.val.obj.carrier s →ₗ[R] X.val.obj.carrier s) := by
  let F := rows ident U names (@kept) (@trees) R D
  let eqRows := (F.map_id (op i)).symm
  let eqModels := congrArg (fun T => T.toFunctor.obj X) eqRows
  change HEq (((eqToHom eqRows).toNatTrans.app X).val.hom.onSort s) _
  rw [Cat.eqToHom_app]
  simpa only [Category.id_comp] using retypeState ident U names R D (𝟙 X) eqModels s

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
