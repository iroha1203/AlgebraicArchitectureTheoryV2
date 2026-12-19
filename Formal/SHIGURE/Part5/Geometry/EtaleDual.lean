import Formal.SHIGURE.Part5.Geometry.EtaleRootAffine
import Formal.SHIGURE.Part5.Geometry.RootDual

/-!
# 補題D.1　空族・双対数・重複する読み出しの茎

## Implementation notes

`splitStalk` で実際の順像の茎を値集合上の関数加群に移す。値集合が一点のときは
その点で評価する。添字を一つ選んで族を作り直すと、元の根スキームへの冪零な
厚み付けを捨ててしまうため、双対数と重複の例ではどちらも二つの因子を残す。
-/

open CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.Limits (IsZero)
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {A Ω : Type u} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ Spec (.of A)) {k : Type u} [CommRing k]
  (y : Spec (.of Ω) ⟶ Spec (.of (Dual k))) (Λ : Type u) [Ring Λ]
  {I : Type*} [Fintype I] (f : I → A)

/-- 補題D.1 の空族の茎は零加群。任意の診断係数環で、空集合上の関数は一意である。 -/
theorem isZero_splitStalk_empty [IsEmpty I] :
    IsZero (stalk x (direct (projection (split f)) Λ).val) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun s t => (splitStalk x Λ f).injective ?_⟩
  funext a
  obtain ⟨i, _⟩ := a.property
  exact isEmptyElim i

/-- 補題D.1 の値集合が一点となる二つの例の共通の同型。
一点性は双対数では `pair_test`、重複では定数関数の像から得る。 -/
def singleValueStalk (a : Ω) (ha : Set.range (atPoint x ∘ f) = {a}) :
    stalk x (direct (projection (split f)) Λ).val ≃ₗ[Λ] Λ := by
  letI : Unique (Set.range (atPoint x ∘ f)) :=
    { default := ⟨a, by rw [ha]; exact Set.mem_singleton a⟩
      uniq := fun t => Subtype.ext (show t.val = a from ha.le t.property) }
  exact (splitStalk x Λ f).trans (LinearEquiv.funUnique _ Λ Λ)

/-- 補題D.1 の `singleValueStalk` は、どの添字における評価でも計算できる。
値集合の一点性により、異なる添字を選んでも同じ値となる。 -/
theorem singleValueStalk_apply (a : Ω) (ha : Set.range (atPoint x ∘ f) = {a})
    (s : stalk x (direct (projection (split f)) Λ).val) (i : I) :
    singleValueStalk x Λ f a ha s =
      splitStalk x Λ f s ⟨atPoint x (f i), i, rfl⟩ := by
  change splitStalk x Λ f s ⟨a, _⟩ = _
  apply congrArg (splitStalk x Λ f s)
  apply Subtype.ext
  exact (show atPoint x (f i) = a from
    Set.mem_singleton_iff.mp (ha.le ⟨i, rfl⟩)).symm

/-- 補題D.1 の定数切断の評価式。幾何点を通る任意の近傍で、値集合の各点に
同じ診断係数を返すことを実際の芽から計算する。 -/
theorem splitStalk_germ_const {U : (Spec (.of A)).Etale} (z : (lifts x).obj U)
    (c : Λ) (a : Set.range (atPoint x ∘ f)) :
    splitStalk x Λ f (germ x (direct (projection (split f)) Λ).val U z
      (LocallyConstant.const (above (projection (split f)) U) (ULift.up c : ULift.{u+1} Λ))) a =
        c := by
  rw [splitStalk_apply, affineStalk_apply, ← ModuleCat.comp_apply, germ_readFiber,
    rootSections_apply]
  rfl

/-- 補題D.1 の重複の例。任意の基底環の同じ読み出しを二回取った茎は係数加群になる。 -/
def repeatedStalk (c : A) :
    stalk x (direct (projection (split (fun _ : Bool => c))) Λ).val ≃ₗ[Λ] Λ :=
  singleValueStalk x Λ _ (atPoint x c) Set.range_const

/-- 補題D.1 の重複の場合の評価式。幾何点での読み出しの値に対応する成分を読む。 -/
theorem repeatedStalk_apply (c : A)
    (s : stalk x (direct (projection (split (fun _ : Bool => c))) Λ).val) (i : Bool) :
    repeatedStalk x Λ c s =
      splitStalk x Λ (fun _ : Bool => c) s ⟨atPoint x c, i, rfl⟩ :=
  singleValueStalk_apply x Λ (fun _ : Bool => c) (atPoint x c) Set.range_const s i

/-- 補題D.1 の重複の例でも、近傍での定数切断の芽から元の診断係数が得られる。 -/
theorem repeatedStalk_germ_const (d : A) {U : (Spec (.of A)).Etale} (z : (lifts x).obj U)
    (c : Λ) :
    repeatedStalk x Λ d (germ x (direct (projection (split (fun _ : Bool => d))) Λ).val U z
      (LocallyConstant.const (above (projection (split (fun _ : Bool => d))) U)
        (ULift.up c : ULift.{u+1} Λ))) = c := by
  rw [repeatedStalk_apply x Λ d _ false, splitStalk_germ_const]

omit [IsAlgClosed Ω] in
/-- 補題D.1 の双対数の二つの読み出しは基底環で異なるが、任意の幾何点での像は零だけ。
冪零元の消滅と非零性は `pair_test` を使う。 -/
theorem dual_pair_range :
    pair k true ≠ pair k false ∧ Set.range (atPoint y ∘ pair k) = {0} := by
  rw [← values_split]
  exact pair_test k (atPoint y)

/-- 補題D.1 の双対数の例。幾何点で零になる二つの読み出しから作った根スキームの
定数層の順像の茎は、任意の診断係数環に対し係数加群一つになる。 -/
def dualStalk : stalk y (direct (projection (split (pair k))) Λ).val ≃ₗ[Λ] Λ :=
  singleValueStalk y Λ (pair k) 0 (dual_pair_range y).2

/-- 補題D.1 の双対数の茎の評価式。零と ε のいずれを選んでも同じ成分を読む。 -/
theorem dualStalk_apply (s : stalk y (direct (projection (split (pair k))) Λ).val) (i : Bool) :
    dualStalk y Λ s =
      splitStalk y Λ (pair k) s ⟨atPoint y (pair k i), i, rfl⟩ :=
  singleValueStalk_apply y Λ (pair k) 0 (dual_pair_range y).2 s i

/-- 補題D.1 の双対数の茎では、任意の近傍での定数切断の芽が元の係数に戻る。 -/
theorem dualStalk_germ_const {U : (Spec (.of (Dual k))).Etale} (z : (lifts y).obj U) (c : Λ) :
    dualStalk y Λ (germ y (direct (projection (split (pair k))) Λ).val U z
      (LocallyConstant.const (above (projection (split (pair k))) U)
        (ULift.up c : ULift.{u+1} Λ))) = c := by
  rw [dualStalk_apply y Λ _ false, splitStalk_germ_const]

end SHIGURE.SmallEtale
