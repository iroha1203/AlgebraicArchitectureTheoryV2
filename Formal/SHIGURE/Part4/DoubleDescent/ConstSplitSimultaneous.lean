import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitPoint
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitTable

/-! # Realizing the whole finite family on one open cover -/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Copying

universe u v
variable {S T : Scheme.{u}} {X Y Z : Type u}

/-- An identification of constant sheaves gives a bijection at every point. -/
def readIso (e : constantCarrier S X ≅ constantCarrier S Y) (s : S) : X ≃ Y where
  toFun := read e.hom s
  invFun := read e.inv s
  left_inv x := by
    have h := read_comp e.hom e.inv s
    rw [e.hom_inv_id] at h
    exact congrFun h.symm x
  right_inv y := by
    have h := read_comp e.inv e.hom s
    rw [e.inv_hom_id] at h
    exact congrFun h.symm y

variable {I : Type v} [Finite I] {D E : I → Type u} [∀ i, Finite (D i)]
  (f : ∀ i, constantCarrier S (D i) ⟶ constantCarrier S (E i))

/-- Simultaneous constancy in §10.1 on all relative tests, with one native function
per table on the whole chart. -/
theorem simultaneous (s : S) (i : I) :
    pull ((tableCover f).f s) (f i) = constantCarrierMap ((tableCover f).X s) (read (f i) s) := by
  apply ConstSplit.ext
  intro t
  rw [read_pull, read_constant]
  exact read_eq f s t i

/-- For isomorphisms, the inverse on that same chart is the constant map of the
inverse bijection. This needs no additional bound on output carriers. -/
theorem simultaneous_inverse (e : ∀ i, constantCarrier S (D i) ≅ constantCarrier S (E i))
    (s : S) (i : I) :
    let C := tableCover (fun j => (e j).hom)
    pull (C.f s) (e i).inv = constantCarrierMap (C.X s) (readIso (e i) s).symm := by
  dsimp only
  apply ConstSplit.ext
  intro t
  rw [read_pull, read_constant]
  have h := read_eq (fun j => (e j).hom) s t i
  funext y
  apply (readIso (e i) s).injective
  change read (e i).hom s _ = _
  rw [← h]
  exact ((readIso (e i) _).apply_symm_apply y).trans ((readIso (e i) s).apply_symm_apply y).symm

end SHIGURE.ConstSplit
