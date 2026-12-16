import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverEquivalence
import Formal.SHIGURE.Part2.Recovery.StructureMaps

/-! # Two identical open charts with a noninvertible map of sheaf structures -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
namespace SHIGURE.SheafCover.Example
open Copying

/-- A single observable sort. -/
def names : Signature.{0} :=
  ⟨Unit, Empty, Empty, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

/-- Its two labels admit a collapse. -/
def labels : Structure names :=
  ⟨fun _ => Bool, (fun x => nomatch x), (fun x => nomatch x), (fun x => nomatch x),
    (fun x => nomatch x), (fun x => nomatch x)⟩

/-- Forget the input label. -/
def forgetLabel : StructureMap labels labels :=
  ⟨fun _ _ => false, (fun x => nomatch x), (fun x => nomatch x), (fun x => nomatch x),
    (fun x => nomatch x), (fun x => nomatch x)⟩

variable (S : Scheme.{0})

/-- Two copies of the same open. -/
def cover : Scheme.OpenCover S :=
  Scheme.Cover.mkOfCovers Bool (fun _ => S) (fun _ => 𝟙 S) (fun x => ⟨false, x, rfl⟩)

/-- Both charts use the constant sheaf of two labels. -/
def charts : StructureCharts (cover S) names where
  chart _ := constantStructure S labels
  transition i j := Iso.refl (constantStructure (CoverOverlap (cover S) i j) labels)

/-- All transitions act by identity on sections. -/
def datum : Data (cover S) names where
  toStructureCharts := charts S
  coherent := by
    intro s
    have h {i j : (cover S).I₀} {V : Over S} (a : CoverLift (cover S) i V)
        (b : CoverLift (cover S) j V) (x : LocallyConstant V.left Bool) :
        ((charts S).carrierCharts s).transitionAt a b x = x := by
      apply LocallyConstant.ext
      intro p
      rfl
    exact ⟨fun a x => h a a x, fun a b c x => by rw [h a b x, h b c x, h a c x]⟩

/-- Both charts collapse the labels, compatibly on all four intersections. -/
def collapse : datum S ⟶ datum S where
  app _ := constantStructureMap S forgetLabel
  comm i j := by
    apply SheafStructure.Hom.ext
    funext s
    ext T x
    apply LocallyConstant.ext
    intro p
    rfl

/-- The same endomorphism acts on the glued matching sheaf. -/
def gluedCollapse : ((datum S).carrierCharts ()).matchingSheaf ⟶
    ((datum S).carrierCharts ()).matchingSheaf :=
  (carrierArrow (collapse S) ()).glue

/-- The category retains the noninvertible endomorphism alongside the identity. -/
theorem contrast [Nonempty S] :
    IsIso (𝟙 (datum S)) ∧ ¬ IsIso (collapse S) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have e : collapse S ≫ collapse S = collapse S := by
    apply hom_ext
    intro i
    apply SheafStructure.Hom.ext
    funext s
    ext T x
    apply LocallyConstant.ext
    intro p
    rfl
  have h' : collapse S = 𝟙 _ := by
    apply (cancel_mono (collapse S)).mp
    rw [e, Category.id_comp]
  let T := Over.mk (𝟙 S)
  let v : LocallyConstant S Bool := LocallyConstant.const S true
  let p : S := Classical.choice inferInstance
  have hf := congrArg (fun f : datum S ⟶ datum S =>
    (show LocallyConstant S Bool from ((f.app false).onSort ()).val.app (op T) v) p) h'
  change false = true at hf
  cases hf

/-- The same distinction persists on the glued structure, with every component recovered. -/
theorem recovered [Nonempty S] :
    IsIso (globalMap (𝟙 (datum S))) ∧ ¬ IsIso (globalMap (collapse S)) := by
  rw [globalMap_isIso_iff, globalMap_isIso_iff, ← isIso_iff, ← isIso_iff]
  exact contrast S

end SHIGURE.SheafCover.Example
