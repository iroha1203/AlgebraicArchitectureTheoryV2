import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveData
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverExample

/-! # A diagonal failure on the two open charts of the sheaf example

The underlying local structures do not change. Using the swap on
every pair is still a structure isomorphism but breaks normalization
on the constant false section of any nonempty member.
-/

noncomputable section
namespace SHIGURE.SheafCover.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Copying Opposite

/-- Exchange the labels of the sole sort. -/
def flipLabels : StructureMap labels labels :=
  ⟨fun _ b => !b, (fun x => nomatch x), (fun x => nomatch x), (fun x => nomatch x),
    (fun x => nomatch x), (fun x => nomatch x)⟩

variable (S : Scheme.{0})

/-- On constant structures this exchange is an involution. -/
theorem flip_twice :
    (show constantStructure S labels ⟶ constantStructure S labels from constantStructureMap S flipLabels) ≫
      (show constantStructure S labels ⟶ constantStructure S labels from constantStructureMap S flipLabels) = 𝟙 _ := by
  apply SheafStructure.Hom.ext
  funext s
  ext T x
  apply LocallyConstant.ext
  intro p
  exact Bool.not_not ((show LocallyConstant T.unop.left Bool from x) p)

/-- A new isomorphism on every actual overlap, including both diagonal ones. -/
def flipped : Nerve.Raw (cover S) names :=
  ⟨(datum S).chart, Pi.isoMk fun a =>
    let W := CoverOverlap (cover S) a.1 a.2
    ⟨constantStructureMap W flipLabels, constantStructureMap W flipLabels,
      flip_twice W, flip_twice W⟩⟩

/-- A single test distinguishes the identity transitions from the swaps. -/
theorem unit_contrast (x : S) :
    Nerve.valid (cover S) names (Nerve.pack (datum S)).obj ∧
    ¬ Nerve.valid (cover S) names (flipped S) := by
  refine ⟨(Nerve.pack (datum S)).property, fun h => ?_⟩
  let a : CoverLift (cover S) false (Over.mk (𝟙 S)) := ⟨𝟙 S, Category.id_comp _⟩
  have e := (h ()).unit a (LocallyConstant.const S false)
  exact (by decide : true ≠ false) (congrArg (fun f : LocallyConstant S Bool => f x) e)

end SHIGURE.SheafCover.Example
