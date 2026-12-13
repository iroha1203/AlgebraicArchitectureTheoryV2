import Formal.SHIGURE.Part3.SemanticChanges.RetainedFamilyReadback

/-! # Four edge identifications for a retained family comparison

## Implementation notes

Keep the four readout functors separately in Theorem 7.6. The two
fixed targets after successive and direct base change need not be
equal. Identifying them would assume strictness. Instead each route
is evaluated in the original family. The equality in Reads is a
consequence for every such diagram, so there is no failing instance.
-/

noncomputable section
namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges NativeCopyingTotalCellReadout

variable {I A B C D : Type*} [Category* I]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {F : Pseudofunctor (LocallyDiscrete I) Cat}
  {G : Pseudofunctor (LocallyDiscrete I) Cat}

/-- The four functors to the original models and their actions on
morphisms, together with the comparison on the retained categories.
No coherence result is part of these data. -/
structure RetainedFamilyDiagram (e : FamilyComparison F G) {a b : I} (k : a ⟶ b)
    (l : A ⥤ B) (m : B ⥤ D) (f : A ⥤ C) (g : C ⥤ D) (χ : l ⋙ m ≅ f ⋙ g) where
  source : A ⥤ F.obj ⟨a⟩
  restricted : B ⥤ G.obj ⟨a⟩
  changed : C ⥤ F.obj ⟨b⟩
  target : D ⥤ G.obj ⟨b⟩
  left : l ⋙ restricted = source ⋙ e.app a
  bottom : m ⋙ target = restricted ⋙ (G.map k.toLoc).toFunctor
  top : f ⋙ changed = source ⋙ (F.map k.toLoc).toFunctor
  right : g ⋙ target = changed ⋙ e.app b
  retained : isoHomTransport χ
  native : isoHomTransport (e.naturality k).symm

/-- Theorems 7.6 and 7.7. Each of the two evaluations of the actual
square gives the original family comparison in all nerve degrees. -/
def RetainedFamilyDiagram.Reads {e : FamilyComparison F G} {a b : I} {k : a ⟶ b}
    {l : A ⥤ B} {m : B ⥤ D} {f : A ⥤ C} {g : C ⥤ D} {χ : l ⋙ m ≅ f ⋙ g}
    (d : RetainedFamilyDiagram e k l m f g χ) (n : ℕ) : Prop :=
  Functor.isoWhiskerRight (retainedNerveSquare l m f g χ n) (changeNerveMap d.target n) ≪≫
      changeNerveMapIso (eqToIso
        (retainedReadPair f g d.source d.changed d.target _ _ d.top d.right)) n =
    changeNerveMapIso (eqToIso
      (retainedReadPair l m d.source d.restricted d.target _ _ d.left d.bottom)) n ≪≫
      Functor.isoWhiskerLeft (changeNerveMap d.source n)
        ((changeNerveFamilyComparison e n).naturality k).symm

/-- The readback follows from the four actions and both transports. -/
theorem RetainedFamilyDiagram.readback {e : FamilyComparison F G} {a b : I} {k : a ⟶ b}
    {l : A ⥤ B} {m : B ⥤ D} {f : A ⥤ C} {g : C ⥤ D} {χ : l ⋙ m ≅ f ⋙ g}
    (d : RetainedFamilyDiagram e k l m f g χ) (n : ℕ) : d.Reads n :=
  retainedFamily_readback e k l m f g d.source d.restricted d.changed d.target
    d.left d.bottom d.top d.right χ d.retained d.native n

end SHIGURE.SemanticChanges
