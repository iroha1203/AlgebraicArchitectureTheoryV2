import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRead

/-!
# Pointwise recovery of maps between constant carriers

For the splitting argument in §10.1, the open fiber of an input section
through a test point lets us compare that section with a constant input
on the base. Naturality along the two maps out of the fiber suffices.
-/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory Opposite Copying

universe u
variable {S : Scheme.{u}} {X Y Z : Type u}

/-- On any relative test in §10.1, `read` computes the action on a locally
constant section at each point, even if the base is disconnected. -/
theorem app_apply (f : constantCarrier S X ⟶ constantCarrier S Y) (U : Over S)
    (a : LocallyConstant U.left X) (t : U.left) :
    (show LocallyConstant U.left Y from f.val.app (op U) a) t = read f (U.hom t) (a t) := by
  let O : U.left.Opens := ⟨a ⁻¹' {a t}, a.isLocallyConstant {a t}⟩
  let V := Over.mk (O.ι ≫ U.hom)
  let i : V ⟶ U := Over.homMk O.ι
  let j : V ⟶ Over.mk (𝟙 S) := Over.homMk V.hom (by simp)
  let v : V.left := ⟨t, rfl⟩
  have ha : (constantCarrier S X).val.map i.op a = nativeState S V (a t) := by
    let b : LocallyConstant V.left X := (constantCarrier S X).val.map i.op a
    change b = LocallyConstant.const V.left (a t)
    exact LocallyConstant.ext (fun z => z.property)
  have hi := FunctorToTypes.naturality _ _ f.val i.op a
  have hj := FunctorToTypes.naturality _ _ f.val j.op (nativeState S (Over.mk (𝟙 S)) (a t))
  rw [ha] at hi
  rw [nativeState_restrict] at hj
  exact congrArg (fun b : LocallyConstant V.left Y => b v) (hi.symm.trans hj)

/-- Agreement of the tables at every point detects equality of the §10.1
carrier maps on all tests, by `app_apply`. -/
theorem ext {f g : constantCarrier S X ⟶ constantCarrier S Y}
    (h : ∀ s : S, read f s = read g s) : f = g := by
  ext U a
  apply LocallyConstant.ext
  intro t
  let c : LocallyConstant U.unop.left X := a
  exact (app_apply f U.unop c t).trans
    ((congrFun (h (U.unop.hom t)) (c t)).trans (app_apply g U.unop c t).symm)

/-- For composable carrier maps in §10.1, `read` carries the composite
to the composite of the two tables at the same point. -/
theorem read_comp (f : constantCarrier S X ⟶ constantCarrier S Y)
    (g : constantCarrier S Y ⟶ constantCarrier S Z) (s : S) :
    read (f ≫ g) s = read g s ∘ read f s := by
  funext x
  exact app_apply g (Over.mk (𝟙 S)) (table f x) s

end SHIGURE.ConstSplit
