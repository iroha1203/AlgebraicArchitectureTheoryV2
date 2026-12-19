import Formal.SHIGURE.Part5.Transport.IntertwiningIdentity
import Formal.SHIGURE.Part5.Transport.IntertwiningMap
import Formal.SHIGURE.Part5.Transport.ConstraintRawTest

/-!
# 構成14.10c　倍化した状態での符号反転の排除

## Implementation notes

順辺が倍化する生記録で検査する。符号反転は整数上の可逆行列であるが、
状態の二乗を返す原始量を保存しない。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining
open GeneralQuadraticExamples ActualModelExamples BoundedPrimitiveBasicExamples
open SHIGURE.Transport.Constraint.Test
namespace Example

/-- 状態だけ符号を反転する階数1の可逆行列。 -/
def signs : PolynomialBasisFamily ℤ (fun _ : SortName => 1)
  | .state => -1
  | .parameter => 1
  | .value => 1

/-- 倍化した生記録の全頂点で符号を反転するラベル。 -/
def flip : Label problem ℤ doubled.index doubled.index := ⟨𝟙 _,fun _ => signs⟩

/-- 行列成分の直接計算。 -/
theorem sign_state (x : Fin 1 → ℤ) :
    signs.natural.app ℤ .state x 0 = -x 0 := by
  rw [PolynomialBasisFamily.natural_app (sig := signature)]
  simp [signs]

/-- 倍化した記録の恒等比較。 -/
theorem doubled_id :
    Matches (sameTerms quadraticSpec) doubled doubled (Label.identity problem ℤ doubled.index) :=
  matches_id quadraticSpec doubled

/-- 不許容の記録の恒等比較にも二元体への係数変更が作用する。 -/
theorem doubled_mod_two_id :
    Matches (sameTerms quadraticSpec) (rawMap problem reduce doubled)
      (rawMap problem reduce doubled) (Label.identity problem (ZMod 2) doubled.index) := by
  have h := matches_map reduce doubled_id
  exact Eq.mp (congrArg (fun f : Label problem (ZMod 2) doubled.index doubled.index =>
    Matches (sameTerms quadraticSpec) (rawMap problem reduce doubled)
      (rawMap problem reduce doubled) f) (Label.map_identity reduce.toRingHom doubled.index)) h

/-- 任意の全代数上の線形族で、状態の符号反転は二乗の量を保存できない。 -/
theorem not_preserving (H : NaturalLinearStateFamily ℤ
    (Interpretation.identity ActualModelExamples.theory).onSort (fun _ => 1) (fun _ => 1))
    (e : ∀ x, H.app ℤ .state x 0 = -x 0) :
    ¬ StructureLinearPreservesAll (Interpretation.identity ActualModelExamples.theory)
      natural natural H := by
  intro h
  have l := (structureLinearPreservesAll_models_iff _ model model H).mp h
  let g := (l ℤ).toModelHom
  let f : model.evaluate ℤ ⟶ model.evaluate ℤ :=
    g ≫ eqToHom (congrArg (fun F : Model ActualModelExamples.theory ⥤ Model ActualModelExamples.theory =>
      F.obj (model.evaluate ℤ)) (Interpretation.pullback_identity ActualModelExamples.theory))
  have neg (x : Fin 1 → ℤ) : f.hom.onSort .state x 0 = -x 0 := by
    simp only [f, Model.comp_apply, Model.eqToHom_apply]
    exact e x
  let xs : Assignment (model.evaluate ℤ).obj.carrier [.state] :=
    Assignment.cons (fun _ => 1) Assignment.empty
  have z := congrArg (fun x : Fin 1 → ℤ => x 0) (f.hom.quantity_comm () xs)
  change f.hom.onSort .state (fun _ => (1 : ℤ) ^ 2) 0 =
    (f.hom.onSort .state (fun _ => 1) 0) ^ 2 at z
  rw [neg,neg] at z
  exact (by decide : (-1 : ℤ) ≠ 1) z

/-- 許容性が破れている場合でも原始写像の保存式が符号反転を排除する。 -/
theorem flip_fails : ¬ Primitive (sameTerms quadraticSpec) doubled doubled flip := by
  intro h
  obtain ⟨H,hp,he⟩ := h ()
  have eq : badRaw.vertex () = natural := quadraticCoefficients_recovers
  change StructureLinearPreservesAll (Interpretation.identity ActualModelExamples.theory)
    (badRaw.vertex ()) (badRaw.vertex ()) H at hp
  rw [eq] at hp
  refine not_preserving H (fun x => ?_) hp
  have h₁ := eq_of_heq (Sigma.mk.inj (he ℤ .state x)).2
  exact (congrFun h₁.symm (0 : Fin 1)).trans (sign_state x)

/-- 逆行列を持つだけでは比較にならない。 -/
theorem flip_not_matches : ¬ Matches (sameTerms quadraticSpec) doubled doubled flip :=
  fun h => flip_fails h.1.primitive


end Example
end Intertwining
end SHIGURE.Transport.Constraint
