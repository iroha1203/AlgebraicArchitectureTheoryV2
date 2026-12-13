import Formal.SHIGURE.Part3.SemanticChanges.RetainedFamilyDiagram

/-! # Reading the raw tensor interchange in the original coefficient family

The two evaluations have different roles. Primitive paths evaluate in the
fixed category. Forgetting the fixed data then reads the comparison in the
family of the original restricted theories. Only the first evaluation is
used to lift isomorphisms.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- API for Theorems 7.6–7.7. Paste a path evaluation with a further
readout of the same comparison, without requiring faithful readout.

## Implementation notes

Compare after evaluating both routes in the native family, as in
Theorem 7.7. Lifting back through the second functor would require
fullness of the functor forgetting the fixed data.
-/
theorem EvaluatedTransport.readback_comp
    {X Y A B C D : Type*} [Category* X] [Category* Y] [Category* A]
    [Category* B] [Category* C] [Category* D]
    {L R : X ⥤ Y} {M N : A ⥤ B} {P Q : C ⥤ D}
    {E : X ⥤ A} {T : Y ⥤ B} {p : A ⥤ C} {s : B ⥤ D}
    (raw : L ≅ R) (χ : M ≅ N) (η : P ≅ Q)
    (left : L ⋙ T ≅ E ⋙ M) (right : R ⋙ T ≅ E ⋙ N)
    (a : M ⋙ s ≅ p ⋙ P) (b : N ⋙ s ≅ p ⋙ Q)
    (ev : Functor.isoWhiskerRight raw T ≪≫ right = left ≪≫ Functor.isoWhiskerLeft E χ)
    (read : Functor.isoWhiskerRight χ s ≪≫ b = a ≪≫ Functor.isoWhiskerLeft p η) :
    Functor.isoWhiskerRight raw (T ⋙ s) ≪≫
        (Functor.isoWhiskerRight right s ≪≫ Functor.isoWhiskerLeft E b) =
      (Functor.isoWhiskerRight left s ≪≫ Functor.isoWhiskerLeft E a) ≪≫
        Functor.isoWhiskerLeft (E ⋙ p) η := by
  apply Iso.ext
  apply NatTrans.ext
  funext z
  have first : T.map (raw.hom.app z) ≫ right.hom.app z =
      left.hom.app z ≫ χ.hom.app (E.obj z) :=
    congrArg (fun i => i.hom.app z) ev
  have second : s.map (χ.hom.app (E.obj z)) ≫ b.hom.app (E.obj z) =
      a.hom.app (E.obj z) ≫ η.hom.app (p.obj (E.obj z)) :=
    congrArg (fun i => i.hom.app (E.obj z)) read
  change s.map (T.map (raw.hom.app z)) ≫ s.map (right.hom.app z) ≫ b.hom.app (E.obj z) =
    (s.map (left.hom.app z) ≫ a.hom.app (E.obj z)) ≫ η.hom.app (p.obj (E.obj z))
  rw [← Category.assoc, ← s.map_comp, first, s.map_comp, Category.assoc, second, Category.assoc]

namespace RetainedFamilyDiagram

open SHIGURE.ConstrainedChanges

variable {I A B C D X Y : Type*} [Category* I] [Category* A] [Category* B]
  [Category* C] [Category* D] [Category* X] [Category* Y]
  {F : Pseudofunctor (LocallyDiscrete I) Cat}
  {G : Pseudofunctor (LocallyDiscrete I) Cat}
  {e : FamilyComparison F G} {a b : I} {k : a ⟶ b}
  {l : A ⥤ B} {m : B ⥤ D} {f : A ⥤ C} {g : C ⥤ D} {χ : l ⋙ m ≅ f ⋙ g}
  (d : RetainedFamilyDiagram e k l m f g χ) (n : ℕ)
  {E : X ⥤ ChangeNerveGroupoid A n} {T : Y ⥤ ChangeNerveGroupoid D n}
  {L R : X ⥤ Y} (raw : L ≅ R)
  (left : L ⋙ T ≅ E ⋙ changeNerveMap l n ⋙ changeNerveMap m n)
  (right : R ⋙ T ≅ E ⋙ changeNerveMap f n ⋙ changeNerveMap g n)

/-- Theorems 7.6–7.7. Test the given raw comparison against the
original coefficient family along both evaluated paths. -/
def ReadsPath : Prop :=
  Functor.isoWhiskerRight raw (T ⋙ changeNerveMap d.target n) ≪≫
      (Functor.isoWhiskerRight right (changeNerveMap d.target n) ≪≫
        Functor.isoWhiskerLeft E (changeNerveMapIso (eqToIso
          (retainedReadPair f g d.source d.changed d.target _ _ d.top d.right)) n)) =
    (Functor.isoWhiskerRight left (changeNerveMap d.target n) ≪≫
      Functor.isoWhiskerLeft E (changeNerveMapIso (eqToIso
        (retainedReadPair l m d.source d.restricted d.target _ _ d.left d.bottom)) n)) ≪≫
      Functor.isoWhiskerLeft (E ⋙ changeNerveMap d.source n)
        ((changeNerveFamilyComparison e n).naturality k).symm

/-- API for Theorems 7.6–7.7. The path evaluation square suffices
because the four edges of the diagram already give the second readout. -/
theorem path_readback
    (ev : Functor.isoWhiskerRight raw T ≪≫ right =
      left ≪≫ Functor.isoWhiskerLeft E (retainedNerveSquare l m f g χ n)) :
    d.ReadsPath n raw left right :=
  EvaluatedTransport.readback_comp
    (p := changeNerveMap d.source n) (s := changeNerveMap d.target n)
    raw (retainedNerveSquare l m f g χ n) ((changeNerveFamilyComparison e n).naturality k).symm
    left right
    (changeNerveMapIso (eqToIso (retainedReadPair l m d.source d.restricted d.target _ _ d.left d.bottom)) n)
    (changeNerveMapIso (eqToIso (retainedReadPair f g d.source d.changed d.target _ _ d.top d.right)) n)
    ev (d.readback n)

end RetainedFamilyDiagram

end SHIGURE.SemanticChanges
