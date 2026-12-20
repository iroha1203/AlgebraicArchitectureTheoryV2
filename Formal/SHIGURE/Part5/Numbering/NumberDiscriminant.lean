import Formal.SHIGURE.Part5.Geometry.ScalarOverlap
import Formal.SHIGURE.Part5.Numbering.NumberRootLocal
import Formal.SHIGURE.Part5.Numbering.NumberStandard
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# 命題D.9・定理16.32　判別式が可逆な部分での根の局所系

## Implementation notes

判別式は係数変更前のものを使い、終結式の Bézout 等式を根代数に写す。
導関数の次数は係数変更で下がり得るため、終結式の行列の大きさは元の次数から決める。
自然数次数が零ならモニック性から多項式は 1 で、根代数は零環になる。
簡約は係数変更を和・積の内側へ進め、普遍根での評価を商写像に直す向きに限る。

任意の基底への制限を扱うため、補題D.6 の引き戻し正方形を
大域関数環への係数変更とその後の引き戻しに分ける。
これにより基底のアフィン性や元の係数環での判別式の可逆性を要しない。
-/

open CategoryTheory AlgebraicGeometry Polynomial SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {A B : Type u} [CommRing A] [CommRing B] {P : A[X]}

/-- 命題D.9 末尾の判別式による判定に使う代数補題。
補題D.6 のモニック多項式を任意の係数射で移し、判別式の像の可逆性から
変更後の普遍根での導関数の可逆性を得る。 -/
theorem isUnit_derivative_map_of_isUnit_discr (hP : P.Monic) (b : A →+* B)
    (hd : IsUnit (b P.discr)) :
    IsUnit (aeval (AdjoinRoot.root (P.map b)) (P.map b).derivative) := by
  by_cases h : P.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hP h
    rw [Polynomial.map_one, AdjoinRoot.aeval_eq, derivative_one, map_zero,
      ← AdjoinRoot.mk_self (f := (1 : B[X])), map_one]
    exact isUnit_one
  obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative
    le_rfl (natDegree_derivative_le P) (.inl h)
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)),
    hP.leadingCoeff, mul_one] at he
  have hm := congrArg (fun f : A[X] => AdjoinRoot.mk (P.map b) (f.map b)) he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_add, map_mul,
    AdjoinRoot.mk_self, zero_mul, zero_add, AdjoinRoot.mk_C] at hm
  rw [derivative_map, AdjoinRoot.aeval_eq]
  refine isUnit_of_dvd_unit ⟨_, hm.symm⟩ ?_
  rw [← map_mul]
  exact (((isUnit_one.neg.pow _).map b).mul hd).map (AdjoinRoot.of (P.map b))

variable {U Z : Scheme.{u}} {t : U ⟶ Spec (.of A)}
  {j : Z ⟶ Spec (.of (AdjoinRoot P))} {q : Z ⟶ U}
  (hP : P.Monic) (h : IsPullback j q (FiniteRoot.projection P) t)
  (hd : IsUnit (Scalar.overlapMap t P.discr))

include hP h hd in
/-- 命題D.9 末尾の適用。補題D.6 の根スキームの表示を与える正方形と
基底上での判別式の可逆性から、根スキーム自身が有限 étale になる。 -/
theorem finite_etale_of_isUnit_discr : IsFinite q ∧ Etale q := by
  refine ⟨MorphismProperty.of_isPullback h (FiniteRoot.isFinite_projection hP), ?_⟩
  have ht : IsPullback j q (FiniteRoot.projection P)
      (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Scalar.overlapMap t))) := by
    rw [Scalar.overlapMap_spec, Category.comp_id]
    exact h
  have hb := ht.of_right' (FiniteRoot.isPullback_spec_map P (Scalar.overlapMap t))
  exact MorphismProperty.of_isPullback hb
    (etale_root_projection _ (hP.map _) (isUnit_derivative_map_of_isUnit_discr hP _ hd))

attribute [local instance] hasSheafifyModule

/-- 命題D.9・定理16.32 の置換加群への局所自明化。連結基底、幾何基点と
ファイバーの列挙は命題D.9、診断係数環は補題D.6 による。
判別式が可逆なら有限 étale 性は上の判定で従い、恒等閉埋め込みの冪零性は
`etaleLocalIso` 内の `nilpotent_identity` で得る。 -/
def discrLocalIso [ConnectedSpace U] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ U) (n : ℕ) (e : Fin n ≃ Fiber x q) (Λ : Type u) [Ring Λ] :
    letI := (finite_etale_of_isUnit_discr hP h hd).1
    letI := (finite_etale_of_isUnit_discr hP h hd).2
    let w := based q n x e
    let p := componentMap x (forget q n) w
    ((change p).sheafPullback (ModuleCat.{u+1} Λ)
      U.smallEtaleTopology (component x (forget q n) w).toScheme.smallEtaleTopology).obj (direct q Λ) ≅
      (constantSheaf (component x (forget q n) w).toScheme.smallEtaleTopology (ModuleCat.{u+1} Λ)).obj
        (ModuleCat.of Λ (ULift.{u+1} (Fiber x q → Λ))) :=
  letI := (finite_etale_of_isUnit_discr hP h hd).1
  letI := (finite_etale_of_isUnit_discr hP h hd).2
  etaleLocalIso q n x e Λ hP h

end SHIGURE.Diagnostic.Numbering
