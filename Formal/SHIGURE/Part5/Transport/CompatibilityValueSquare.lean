import Formal.SHIGURE.Part5.Transport.CompatibilityValueObservations
import Formal.SHIGURE.Part5.Transport.CompatibilityValueMaps

/-!
# 構成14.10c　原始値から最終値への可換式

## Implementation notes

宣言制限では支持のある各原始式の値が変わらず、値の組の長さも保たれる。
二つの宣言制限の合成は、順に残した座標での実際の評価として比較する。
値条件への作用は、比較不変な観測を指定したときに部分型上の写像と照合する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility

open Restriction

variable {k R S T U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra k R] [Algebra k S] [Algebra k T] [Algebra k U]
    {D : Input k} {n m : ℕ} (C : Plan D)

section Inputs

variable (q : Inputs D n)
    (h : ∀ i j, (↑(q i j).vars : Set (D.spec i).Coordinate) ⊆
      retainedDiagramCoordinates (D.spec i) (C.atIndex i).names)

/-- 設定14.9(4) の宣言制限と最終演算の正方形。係数変更後に式を制限する経路。 -/
theorem evaluate_select_map (p : Fin m → MvPolynomial (Fin n) k)
    (b : R →ₐ[k] S) (x : Record D R) :
    evaluate p (read (smaller C) (selectedInputs C q h)
      ((Restriction.select C S).obj ((send D b).obj x))) =
      values b.toRingHom (evaluate p (read D q x)) := by
  rw [read_select_map, evaluate_map]

/-- 設定14.9(4) の合成。二段の宣言制限のたびに支持を検査して原始値を運ぶ。 -/
theorem read_select_comp (B : Plan (smaller C))
    (g : ∀ i j, (↑(selectedInputs C q h i j).vars : Set ((smaller C).spec i).Coordinate) ⊆
      retainedDiagramCoordinates ((smaller C).spec i) (B.atIndex i).names)
    (b : R →ₐ[k] S) (c : S →ₐ[k] U) (x : Record D R) :
    read (smaller B) (selectedInputs B (selectedInputs C q h) g)
      ((Restriction.select B U).obj ((send (smaller C) c).obj
        ((Restriction.select C S).obj ((send D b).obj x)))) =
      values (c.comp b).toRingHom (read D q x) := by
  rw [read_select_map, read_select_map]
  exact values_comp b.toRingHom c.toRingHom _

/-- 同じ原始式を保持する直接の宣言制限と二段の宣言制限は、係数変更を含めて
同じ最終値になる。保持した他の宣言が違っても、この式の支持だけで比較できる。 -/
theorem evaluate_select_direct (B : Plan (smaller C)) (F : Plan D)
    (g : ∀ i j, (↑(selectedInputs C q h i j).vars : Set ((smaller C).spec i).Coordinate) ⊆
      retainedDiagramCoordinates ((smaller C).spec i) (B.atIndex i).names)
    (a : ∀ i j, (↑(q i j).vars : Set (D.spec i).Coordinate) ⊆
      retainedDiagramCoordinates (D.spec i) (F.atIndex i).names)
    (p : Fin m → MvPolynomial (Fin n) k)
    (b : R →ₐ[k] S) (c : S →ₐ[k] U) (x : Record D R) :
    evaluate p (read (smaller B) (selectedInputs B (selectedInputs C q h) g)
      ((Restriction.select B U).obj ((send (smaller C) c).obj
        ((Restriction.select C S).obj ((send D b).obj x))))) =
    evaluate p (read (smaller F) (selectedInputs F q a)
      ((Restriction.select F U).obj ((send D (c.comp b)).obj x))) := by
  rw [read_select_comp, read_select_map]

/-- 構成14.10c の係数正方形と宣言制限。原始値を第一経路で運ぶ途中に制限しても、
元の最終値に第二経路を作用させた組が得られる。 -/
theorem evaluate_select_square (p : Fin m → MvPolynomial (Fin n) k)
    {b : R →ₐ[k] S} {c : S →ₐ[k] U} {a : R →ₐ[k] T} {d : T →ₐ[k] U}
    (e : c.comp b = d.comp a) (x : Record D R) :
    evaluate p (read (smaller C) (selectedInputs C q h)
      ((send (smaller C) c).obj ((Restriction.select C S).obj ((send D b).obj x)))) =
      values d.toRingHom (values a.toRingHom (evaluate p (read D q x))) := by
  have hread : read (smaller C) (selectedInputs C q h)
      ((send (smaller C) c).obj ((Restriction.select C S).obj ((send D b).obj x))) =
      values c.toRingHom (read (smaller C) (selectedInputs C q h)
        ((Restriction.select C S).obj ((send D b).obj x))) :=
    funext (read_map (smaller C) c (selectedInputs C q h) _)
  rw [hread, read_select_map, evaluate_square e]

end Inputs

/-- 設定14.9(4) の逆順の経路。制限先で比較不変な観測を指定し、宣言制限の後に
係数を変えると、引き戻した観測の最終値に係数変更を施した組が得られる。 -/
theorem output_select_map (v : Observation (smaller C) n m) (b : R →ₐ[k] S) (x : Record D R) :
    evaluate v.output (read (smaller C) v.coordinates
      ((send (smaller C) b).obj ((Restriction.select C R).obj x))) =
      values b.toRingHom (evaluate (pullObservation C v).output
        (read D (pullObservation C v).coordinates x)) :=
  (output_map (smaller C) b v _).trans
    (congrArg (values b.toRingHom) (output_pull C v x).symm)

/-- 設定14.9(3)(4) の値条件。引き戻しで値条件を満たす記録は、宣言制限と係数変更の後で
部分関手の作用が指定する値を取る。 -/
theorem output_select_region (v : Observation (smaller C) n m) (V : Region k m)
    (b : R →ₐ[k] S) (x : Record D R)
    (hx : evaluate (pullObservation C v).output
      (read D (pullObservation C v).coordinates x) ∈ V.locus R) :
    evaluate v.output (read (smaller C) v.coordinates
      ((Restriction.select C S).obj ((send D b).obj x))) =
      (regionMap V b ⟨_,hx⟩).val := by
  rw [select_change, output_select_map, regionMap_val]

end SHIGURE.Transport.Constraint.Compatibility
