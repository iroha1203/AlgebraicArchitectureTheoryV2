import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext

/-! # 通常 Tensor の支持付き比較表示からの係数変更と Segal 比較

第7章定理7.6–7.7 の接続。単位・二段は標的の固定データが異なるため、
元の固定データで各段を実行してから、共通の制限理論の nerve で比較する。

## Implementation notes

定理7.7の係数変更では、反復像と直接像の固定部分が同型であっても
厳密には異なる。両者の経路を制限理論で読み、実際の係数比較を適用する。
固定条件を忘れる関手の充満性や、異なる二つの固定部分の等号は用いない。
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (U : ChosenContextFamily ident)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

local notation "paths[" Q "," d "]" =>
  retainedRawPathsEquivalence ident names (@kept) U (@trees) Q d
local notation "forget[" Q "," d "]" =>
  forgetTotal ident U names (@kept) (@trees) Q d
local notation "maps[" Q "," d "," f "]" =>
  retainedRawCoefficientPaths ident names (@kept) U (@trees) Q d f
local notation "read[" Q "," d "," f "]" =>
  retainedRawCoefficientPaths_evaluation ident names (@kept) U (@trees) Q d f
local notation "E" => restrictedTheoryFunctor ident U
local notation "image[" f "," d "]" => Functor.obj (fixedDataChange f) d

/-- Theorem 7.7 ambient evaluation. Evaluate a retained primitive path and forget its fixed reduct
to compare chains with different prescribed data. -/
def retainedRawAmbient (n : ℕ) :=
  (paths[R, D] n).functor ⋙ changeNerveMap (forget[R, D]) n

local notation "ambient[" Q "," d "]" =>
  retainedRawAmbient ident names (@kept) U (@trees) Q d

variable {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)

/-- Theorem 7.7 coefficient comparison. Forgetting fixed data after transport identifies the
retained path action with scalar extension in the common restricted theory. -/
def retainedRawAmbientChange (n : ℕ) :
    maps[R, D, b] n ⋙ ambient[S, image[b, D]] n ≅
      ambient[R, D] n ⋙ changeNerveMap (mixedTotalCoefficientChange E b) n := by
  let ev := (paths[R, D] n).functor
  let src := forget[R, D]
  let tgt := forget[S, image[b, D]]
  let act := totalCoefficientChange ident U names (@kept) (@trees) b D
  let native := mixedTotalCoefficientChange E b
  have square : act ⋙ tgt = src ⋙ native :=
    total_coefficient_forget ident U names (@kept) (@trees) b D
  exact Functor.isoWhiskerRight (read[R, D, b] n) (changeNerveMap tgt n) ≪≫
    Functor.isoWhiskerLeft ev ((changeNerveMapComp act tgt n).symm ≪≫
      changeNerveMapIso (eqToIso square) n ≪≫ changeNerveMapComp src native n)

local notation "change[" Q "," d "," f "]" =>
  retainedRawAmbientChange ident names (@kept) U (@trees) Q d f

/-- Theorems 7.6–7.7 unit comparison. The ambient scalar unit compares evaluation before and after
acting on retained paths by the identity coefficient map. -/
def retainedRawAmbientUnit (n : ℕ) :
    maps[R, D, (𝟙 R)] n ⋙ ambient[R, image[(𝟙 R), D]] n ≅ ambient[R, D] n :=
  change[R, D, (𝟙 R)] n ≪≫
    Functor.isoWhiskerLeft (ambient[R, D] n)
      (changeNerveMapIso (mixedTotalCoefficientUnit E R) n ≪≫ changeNerveMapId _ n) ≪≫
    Functor.rightUnitor _

/-- Theorems 7.6–7.7 tower comparison. Evaluate each step in its own fixed fiber, then use the
ambient compositor to compare successive and direct transport. -/
def retainedRawAmbientTower (n : ℕ) :
    (maps[R, D, b] n ⋙ maps[S, image[b, D], c] n) ⋙
      ambient[T, image[c, image[b, D]]] n ≅
    maps[R, D, (b ≫ c)] n ⋙ ambient[T, image[(b ≫ c), D]] n :=
  EvaluatedTransport.paste (change[R, D, b] n) (change[S, image[b, D], c] n) ≪≫
    Functor.isoWhiskerLeft (ambient[R, D] n)
      ((changeNerveMapComp (mixedTotalCoefficientChange E b) (mixedTotalCoefficientChange E c) n).symm ≪≫
        changeNerveMapIso (mixedTotalCoefficientComposition E b c) n) ≪≫
    (change[R, D, (b ≫ c)] n).symm

/-- Equation (7.2) coefficient comparison. Naturality of retained path evaluation transports the
gluing isomorphisms together with the edges under scalar extension. -/
def retainedRawCoefficientSegal (n : ℕ) :=
  evaluatedPathSegalNaturality n (totalCoefficientChange ident U names (@kept) (@trees) b D)
    (paths[R, D] (n + 2)) (paths[S, image[b, D]] (n + 2))
    (maps[R, D, b] (n + 2)) (read[R, D, b] (n + 2))

variable {V : ChosenContextFamily ident} (inside : U ≤ V)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (V.val i)) (V.val l))

/-- Equation (7.2) restriction comparison. Apply Segal naturality to the supported inclusion so the
split path retains its restricted gluing isomorphisms. -/
def retainedRawContextSegal (n : ℕ) :=
  evaluatedPathSegalNaturality n
    (nestedContextRestriction ident inside names (@kept) (@trees) (@treesV) R D)
    (retainedRawPathsEquivalence ident names (@kept) V (@treesV) R D (n + 2))
    (paths[R, D] (n + 2))
    (retainedRawContextPaths ident names (@kept) inside (@trees) (@treesV) R D (n + 2))
    (retainedRawContextPaths_evaluation ident names (@kept) inside (@trees) (@treesV) R D (n + 2))

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
