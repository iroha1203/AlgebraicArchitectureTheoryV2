import Formal.SHIGURE.Part3.SemanticChanges.RetainedReadCell

/-! # Scalar unit and composition for retained context comparisons

## Implementation notes

Use the four readout functors from Theorem 7.6 to compute the two
cells before comparing them. The second cell is evaluated by readAt
on the actual first image. A common fixed target would require an
equality between independently constructed coefficient images.
ScalarUnit and ScalarTower hold for every diagram with these actions,
as proved below. Arbitrary path cells can fail, as in RetainedPathExample.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.RetainedFamilyDiagram

open CategoryTheory SHIGURE.ConstrainedChanges

variable {I A B C D : Type*} [Category* I]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {F : Pseudofunctor (LocallyDiscrete I) Cat}
  {G : Pseudofunctor (LocallyDiscrete I) Cat}
  {e : FamilyComparison F G} {a b : I} {k : a ⟶ b}
  {l : A ⥤ B} {m : B ⥤ D} {f : A ⥤ C} {g : C ⥤ D} {χ : l ⋙ m ≅ f ⋙ g}

local notation "comparison" n:max => changeNerveFamilyComparison e n

local notation "first[" d "," X "," n "]" => Functor.obj (changeNerveMap (source d) n) X
local notation "cell" d:max X:max => NatTrans.app (Iso.hom (readCell d _)) X

/-- Theorem 7.6–7.7. The unit is that of the original family,
even when the target after changing by identity has different fixed data. -/
def ScalarUnit (d : RetainedFamilyDiagram e (𝟙 a) l m f g χ)
    {n : ℕ} (X : ChangeNerveGroupoid A n) : Prop :=
    cell d X ≫ (Cat.Hom.toNatIso ((changeNerveFamily G n).mapId ⟨a⟩)).hom.app
        (((comparison n).app a).obj (first[d,X,n])) =
      ((comparison n).app a).map
        ((Cat.Hom.toNatIso ((changeNerveFamily F n).mapId ⟨a⟩)).hom.app (first[d,X,n]))

/-- The law follows by reading the actual comparisons in the nerve family. -/
theorem scalarUnit (d : RetainedFamilyDiagram e (𝟙 a) l m f g χ)
    {n : ℕ} (X : ChangeNerveGroupoid A n) :
    ScalarUnit d X := by
  unfold ScalarUnit
  rw [readCell_eq]
  exact (comparison n).unit a (first[d,X,n])

variable {C' D' C'' D'' : Type*}
  [Category* C'] [Category* D'] [Category* C''] [Category* D'']
  {c : I} {j : b ⟶ c}
  {m' : D ⥤ D'} {f' : C ⥤ C'} {g' : C' ⥤ D'} {χ' : g ⋙ m' ≅ f' ⋙ g'}
  {m'' : B ⥤ D''} {f'' : A ⥤ C''} {g'' : C'' ⥤ D''} {χ'' : l ⋙ m'' ≅ f'' ⋙ g''}

/-- Reading after the first coefficient action supplies the actual input of the next square. -/
theorem nextInput (d : RetainedFamilyDiagram e k l m f g χ)
    (next : RetainedFamilyDiagram e j g m' f' g' χ') (same : next.source = d.changed)
    {n : ℕ} (X : ChangeNerveGroupoid A n) :
    (changeNerveMap next.source n).obj ((changeNerveMap f n).obj X) =
      ((changeNerveFamily F n).map k.toLoc).toFunctor.obj (first[d,X,n]) := by
  rw [same]
  exact congrArg (fun L => (changeNerveMap L n).obj X) d.top

/-- Theorem 7.6–7.7. Compare two successive retained actions with
the direct action at every chain. Neither common target fixed data
nor strict coefficient composition is assumed. -/
def ScalarTower (d : RetainedFamilyDiagram e k l m f g χ)
    (next : RetainedFamilyDiagram e j g m' f' g' χ')
    (direct : RetainedFamilyDiagram e (k ≫ j) l m'' f'' g'' χ'')
    (middle : next.source = d.changed) (start : direct.source = d.source)
    {n : ℕ} (X : ChangeNerveGroupoid A n) : Prop :=
    direct.readAt X (first[d,X,n]) (congrArg (fun L => (changeNerveMap L n).obj X) start) ≫
        (Cat.Hom.toNatIso ((changeNerveFamily G n).mapComp k.toLoc j.toLoc)).hom.app
          (((comparison n).app a).obj (first[d,X,n])) =
      ((comparison n).app c).map
        ((Cat.Hom.toNatIso ((changeNerveFamily F n).mapComp k.toLoc j.toLoc)).hom.app (first[d,X,n])) ≫
      next.readAt ((changeNerveMap f n).obj X) _ (d.nextInput next middle X) ≫
      ((changeNerveFamily G n).map j.toLoc).toFunctor.map (cell d X)

/-- The law follows by reading the actual comparisons in the nerve family. -/
theorem scalarTower (d : RetainedFamilyDiagram e k l m f g χ)
    (next : RetainedFamilyDiagram e j g m' f' g' χ')
    (direct : RetainedFamilyDiagram e (k ≫ j) l m'' f'' g'' χ'')
    (middle : next.source = d.changed) (start : direct.source = d.source)
    {n : ℕ} (X : ChangeNerveGroupoid A n) :
    ScalarTower d next direct middle start X := by
  unfold ScalarTower
  rw [readAt_eq, readAt_eq, readCell_eq]
  exact (comparison n).composition k j (first[d,X,n])

end SHIGURE.SemanticChanges.RetainedFamilyDiagram
