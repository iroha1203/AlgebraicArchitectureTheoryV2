import Formal.SHIGURE.Part4.DoubleDescent.SheafGridTests
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisExample
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareCoefficient

/-! # The separate equations and the mixed square in the grid of Example 10.5

## Implementation notes

Retain both private sorts in the original sheaf structures. The two
directions below act on precisely the same cells, so a failure on the
shared sort is a failure of the square on the whole structures.
-/

noncomputable section
namespace SHIGURE.SheafGrid.Example
open AlgebraicGeometry CategoryTheory Copying MixedSquare.Example SheafSupport.AxisExample
variable {S : Scheme.{0}} (C : Scheme.OpenCover.{0} S)

/-- The two labels on every retained sort of both contexts. -/
def labels : Cells C declarationCover := fun i a => charts (C.X a) i

/-- Identity identifications on every geometric overlap. -/
def coeff : Transition.Data (grid C declarationCover).p (grid C declarationCover).q :=
  ⟨labels C, Pi.isoMk fun _ => Pi.isoMk fun _ =>
    ⟨⟨fun _ => 𝟙 _, (fun p => nomatch p.val), (fun p => nomatch p.val), (fun p => nomatch p.val),
        (fun p => nomatch p.val), (fun p => nomatch p.val)⟩,
      ⟨fun _ => 𝟙 _, (fun p => nomatch p.val), (fun p => nomatch p.val), (fun p => nomatch p.val),
        (fun p => nomatch p.val), (fun p => nomatch p.val)⟩,
      SheafStructure.Hom.ext (funext fun _ => Category.id_comp _),
      SheafStructure.Hom.ext (funext fun _ => Category.id_comp _)⟩⟩

/-- Coefficient descent holds on every sort, including the two private ones. -/
theorem coeff_ok : horizontal C declarationCover (coeff C) :=
  fun _ _ => coeffCharts_coherent C

variable (e : ∀ a, two (C.X a) ≅ two (C.X a))

/-- The pairwise declaration maps use the chosen exchange and its inverse. -/
def decl : Transition.Data (grid C declarationCover).r (grid C declarationCover).s :=
  (groupDeclarations C declarationCover).obj fun a =>
    ⟨charts (C.X a), Pi.isoMk fun z =>
      let g := theta (C.X a) (e a) z.1 z.2
      ⟨along (C.X a) z g.hom, back (C.X a) z g.inv,
        SheafStructure.Hom.ext (funext fun _ => g.hom_inv_id),
        SheafStructure.Hom.ext (funext fun _ => g.inv_hom_id)⟩⟩

/-- Independently of the exchange on each open, declaration descent holds there. -/
theorem decl_ok : vertical C declarationCover (decl C e) := by
  intro a
  apply (SheafSupport.valid_iff_edges declarationCover _).mpr
  exact ⟨fun i _ _ => theta_self _ (e a) i, fun i j k _ _ _ _ => theta_comp _ (e a) i j k⟩

/-- Taking identities on every open also satisfies the mixed square. -/
theorem consistent_grid : (grid C declarationCover).Mixed (X := labels C)
    (coeff C).iso (decl C (fun _ => Iso.refl _)).iso := by
  funext ⟨i,j⟩ ab
  apply SheafStructure.Hom.ext
  funext s
  cases i <;> cases j <;> rfl

/-- For the same cells, the mixed square fails if the two opens disagree on
the exchange. A point of the actual fiber product distinguishes the sections. -/
theorem incompatible (a b : C.I₀) (x : CoverOverlap C a b)
    (ha : e a = Iso.refl _) (hb : e b = swap _) :
    ¬ (grid C declarationCover).Mixed (X := labels C) (coeff C).iso (decl C e).iso := by
  intro h
  have w := congrArg (fun f => (f (false,true) (a,b)).onSort
    ⟨none,shared false,shared true⟩) h
  let f := CategoryTheory.Limits.pullback.fst (C.f a) (C.f b)
  let g := CategoryTheory.Limits.pullback.snd (C.f a) (C.f b)
  change ConstSplit.pull f (e a).hom ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ ConstSplit.pull g (e b).hom at w
  rw [ha, hb, Iso.refl_hom, pull_identity, pull_swap] at w
  exact swap_ne _ x (by simpa using w.symm)

end SHIGURE.SheafGrid.Example
