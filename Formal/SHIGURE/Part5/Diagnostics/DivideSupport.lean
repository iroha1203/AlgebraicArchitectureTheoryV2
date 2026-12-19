import Formal.SHIGURE.Part5.Diagnostics.DivideCells

/-!
# 定理16.22　辺分割の支持

## Implementation notes

中心面の支持を動かさず、出現別の辺と追加面はいずれも e と同じ支持にする。旧名を介して三辺への包含を一様に導けるため、分割を受ける面の集合を列挙する必要がない。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable (e : K.E)

variable (U : Support K T)

/-- 定理16.22 の辺分割の支持。c と新頂点の支持は始点の支持。 -/
def support : Support (cells (K := K) e) T where
  v
    | none => U.v (K.s e)
    | some x => U.v x
  e
    | none => U.v (K.s e)
    | some none => U.e e
    | some (some a) => U.e (original (K := K) e a)
  f
    | .inl g => U.f g
    | .inr _ => U.e e

/-- 定理16.22 の新頂点と分割した二辺の支持公式。 -/
theorem support_split :
    (support e U).v none = U.v (K.s e) ∧ (support e U).e none = U.v (K.s e) ∧
      (support e U).e (some none) = U.e e := ⟨rfl,rfl,rfl⟩

/-- 定理16.22 の各出現の辺と追加面は辺 e と同じ支持。 -/
theorem support_occ (o : Occ (K := K) e) :
    (support e U).e (some (some (.inr o))) = U.e e ∧
    (support e U).f (.inr o) = U.e e := ⟨rfl,rfl⟩

/-- 定理16.22 の中心面の支持とその三辺の支持は元の位置の支持と一致する。 -/
theorem support_center (g : K.F) (i : Fin 3) :
    (support e U).f (.inl g) = U.f g ∧
    (support e U).e (some (some (link e g i))) = U.e (side K g i) :=
  ⟨rfl,congrArg U.e (original_link e g i)⟩

/-- 定理16.22 の辺分割は一般の face 単調性を保つ。 -/
theorem mono (hu : U.FaceMono) : (support e U).FaceMono where
  src
    | none => Set.Subset.rfl
    | some none => hu.src e
    | some (some a) => hu.src (original (K := K) e a)
  tgt
    | none => Set.Subset.rfl
    | some none => hu.tgt e
    | some (some a) => hu.tgt (original (K := K) e a)
  first
    | .inr _ => hu.src e
    | .inl g => (hu.first g).trans (le_of_eq (support_center e U g 0).2.symm)
  middle
    | .inr _ => Set.Subset.rfl
    | .inl g => (hu.middle g).trans (le_of_eq (support_center e U g 1).2.symm)
  last
    | .inr _ => Set.Subset.rfl
    | .inl g => (hu.last g).trans (le_of_eq (support_center e U g 2).2.symm)

end Division

end SHIGURE.Diagnostic.Deformation
