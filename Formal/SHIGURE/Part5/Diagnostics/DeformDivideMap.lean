import Formal.SHIGURE.Part5.Diagnostics.DeformCellMap

/-!
# 定理16.22　辺分割の収縮と命題16.2 の原始比較

## Implementation notes

式(16.22a) の収縮で零に移る辺 c と追加面を、命題16.2 の退化として表す。
係数環上での鎖写像条件だけでは退化面の整数交代和を確認できないため、
先に各出現の三辺を追って `Compatible` を示し、その後に任意係数で
既存の収縮と基底上で比較する。
`simps` はセル対応の各射影を次数ごとの像の式に簡約する。
-/

universe u v

noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Division

variable {K : Cells.{u}} {T : Type v} (e : K.E)

/-- 定理16.22 の辺分割の収縮を命題16.2 のセル対応で表す。
§16.8 の指定辺の始点に新頂点を戻し、出現辺と b を指定辺に戻す。 -/
@[simps]
def cellMap (e : K.E) : CellMap (cells (K := K) e) K where
  v
    | none => K.s e
    | some x => x
  e
    | none => none
    | some none => some e
    | some (some a) => some (original (K := K) e a)
  f
    | .inl g => some g
    | .inr _ => none

/-- 定理16.22 の中心面では `original_link` で旧辺を復元し、
追加面では各出現で整数交代和が消える。命題16.2 の接続条件が従う。 -/
theorem compatible : (cellMap (K := K) e).Compatible where
  edge := by
    rintro (_ | (_ | a)) b h <;> cases h <;> exact ⟨rfl, rfl⟩
  collapse := by
    rintro (_ | (_ | a)) h <;> cases h
    rfl
  face := by
    rintro (g | o) b h <;> cases h
    exact ⟨congrArg some (original_link e g 0), congrArg some (original_link e g 1),
      congrArg some (original_link e g 2)⟩
  cancel := by
    rintro (g | o) h <;> cases h
    change (0 : K.E →₀ ℤ) - Finsupp.single e 1 + Finsupp.single e 1 = 0
    exact sub_add_cancel _ _

/-- 定理16.22 の支持指定から命題16.2 の支持条件を得る。
非退化セルでは支持が等しいので元の支持に face 単調性を要しない。 -/
theorem maps (U : Support K T) : (cellMap e).MapsSupport id (support e U) U where
  vertex := by
    rintro (_ | x) t h <;> exact h
  edge := by
    rintro (_ | (_ | a)) b h <;> cases h <;> exact fun _ ht => ht
  face := by
    rintro (g | o) b h <;> cases h
    exact fun _ ht => ht

/-- 定理16.22 の収縮は命題16.2 のセル対応から得る鎖写像に等しい。
§16.8 の任意の可換係数環で三つの基底公式を使う。 -/
theorem r_eq (Λ : Type*) [CommRing Λ] :
    r (K := K) e Λ = fromMap (cellMap e) (compatible e) Λ := by
  apply fromMap_ext
  · intro x
    rw [r_v]
    cases x <;> rfl
  · intro x
    rw [r_e]
    rcases x with _ | (_ | a) <;> rfl
  · intro x
    rw [r_f]
    cases x <;> rfl

end SHIGURE.Diagnostic.Deformation.Division
