import Formal.SHIGURE.Part5.Transport.CompatibilityValuePull

/-!
# 構成14.10c　比較不変な読み取りと宣言制限

## Implementation notes

設定14.9(3) は各文脈で原始式の比較不変性を課す。制限先の全ての比較が元の
比較から来るとは仮定しない。制限先の観測を指定すれば引き戻しで元の不変性と
支持が同時に得られる。逆向きには、支持された式を制限してから、制限先での
比較不変性を確認する。いずれの向きでも原始値に施す最終演算は共通である。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility

open Restriction

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {D : Input k} {n m : ℕ} (C : Plan D)

/-- 設定14.9(4) の原始読み取りを制限先から指定した場合の宣言制限の式。 -/
theorem read_pull (q : Inputs (smaller C) n) (x : Record D R) :
    read D (pullInputs C q) x = read (smaller C) q ((Restriction.select C R).obj x) := by
  have h := read_select C (pullInputs C q) (pullInputs_support C q) x
  rw [selectedInputs_pull] at h
  exact h.symm

/-- 設定14.9(3) の制限先の比較不変性を、比較を制限する関手で引き戻す。 -/
def pullObservation (o : Observation (smaller C) n m) : Observation D n m where
  coordinates := pullInputs C o.coordinates
  output := o.output
  fixed {A} _ _ {x y} f j := by
    rw [read_pull, read_pull]
    exact o.fixed ((Restriction.select C A).map f) j

/-- 構成14.10c の引き戻しと有限演算の可換式。 -/
theorem output_pull (o : Observation (smaller C) n m) (x : Record D R) :
    evaluate (pullObservation C o).output (read D (pullObservation C o).coordinates x) =
      evaluate o.output (read (smaller C) o.coordinates ((Restriction.select C R).obj x)) :=
  congrArg (evaluate o.output) (read_pull C o.coordinates x)

variable (o : Observation D n m)
    (h : ∀ i j, (↑(o.coordinates i j).vars : Set (D.spec i).Coordinate) ⊆
      retainedDiagramCoordinates (D.spec i) (C.atIndex i).names)
    (fixed : ∀ {A : Type u} [CommRing A] [Algebra k A] {x y : Record (smaller C) A},
      (x ⟶ y) → ∀ j, read (smaller C) (selectedInputs C o.coordinates h) x j =
        read (smaller C) (selectedInputs C o.coordinates h) y j)

/-- 構成14.10c の制限先で設定14.9(3) を満たす原始式を同じ有限演算に渡す。 -/
def selectedObservation : Observation (smaller C) n m where
  coordinates := selectedInputs C o.coordinates h
  output := o.output
  fixed := fixed

/-- 設定14.9(4) の制限先での不変性は、引き戻した観測では元の式の復元から従う。 -/
theorem fixed_after_pull (v : Observation (smaller C) n m)
    {A : Type u} [CommRing A] [Algebra k A] {x y : Record (smaller C) A}
    (f : x ⟶ y) (j : Fin n) :
    let q := selectedInputs C (pullObservation C v).coordinates (pullInputs_support C v.coordinates)
    read (smaller C) q x j = read (smaller C) q y j := by
  have e : selectedInputs C (pullObservation C v).coordinates (pullInputs_support C v.coordinates) =
      v.coordinates := selectedInputs_pull C v.coordinates
  dsimp only
  rw [e]
  exact v.fixed f j

/-- 設定14.9(3) の観測を原始式と有限演算で比較する補題。 -/
private theorem observation_ext {x y : Observation D n m}
    (a : x.coordinates = y.coordinates) (b : x.output = y.output) : x = y := by
  cases x
  cases y
  cases a
  cases b
  rfl

/-- 構成14.10c の往復。支持された観測は制限先の観測から復元できる。 -/
theorem pullObservation_selected : pullObservation C (selectedObservation C o h fixed) = o :=
  observation_ext (pullInputs_selected C o.coordinates h) rfl

/-- 構成14.10c の逆の往復。制限先の観測から作った観測では追加の入力が要らない。 -/
theorem selectedObservation_pull (v : Observation (smaller C) n m) :
    selectedObservation C (pullObservation C v) (pullInputs_support C v.coordinates)
      (fixed_after_pull C v) = v :=
  observation_ext (selectedInputs_pull C v.coordinates) rfl

end SHIGURE.Transport.Constraint.Compatibility
