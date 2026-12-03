import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeTransport

/-! The reference lift of commuting native context and coefficient squares. -/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

variable {X Y Z Z' K L L' N : Type*}
variable [Category* X] [Category* Y] [Category* Z] [Category* Z']
variable [Category* K] [Category* L] [Category* L'] [Category* N]
variable {r : X ⥤ K} {s : Y ⥤ L} {s' : Z' ⥤ L'} {t : Z ⥤ N}
variable {M : K} {U : N}

/-- Equality of endpoint and retained functors lifts to equality on
references, when the designated final reference images agree. -/
theorem referenceMap_congr_both {P Q : X ⥤ Z} {C E : K ⥤ N}
    (p : P = Q) (c : C = E)
    {a : P ⋙ t = r ⋙ C} {b : Q ⋙ t = r ⋙ E}
    {v : C.obj M ≅ U} {w : E.obj M ≅ U}
    (image : eqToIso (Functor.congr_obj c M) ≪≫ w = v) :
    referenceMap P C a v = referenceMap Q E b w := by
  subst Q
  subst E
  simp only [Functor.congr_obj, eqToIso_refl, Iso.refl_trans] at image
  subst w
  rfl

/-- A commuting mixed square of model functors and retained-model functors
commutes at the actual referenced models. The opposite path is compared
with the same final fixed model by the given model equality. -/
theorem referenceMap_mixed_square
    (P : X ⥤ Y) (Q : Y ⥤ Z) (P' : X ⥤ Z') (Q' : Z' ⥤ Z)
    (C : K ⥤ L) (E : L ⥤ N) (C' : K ⥤ L') (E' : L' ⥤ N)
    (a : P ⋙ s = r ⋙ C) (b : Q ⋙ t = s ⋙ E)
    (a' : P' ⋙ s' = r ⋙ C') (b' : Q' ⋙ t = s' ⋙ E')
    (p : P ⋙ Q = P' ⋙ Q') (c : C ⋙ E = C' ⋙ E') :
    referenceMap P C a (Iso.refl (C.obj M)) ⋙
      referenceMap Q E b (Iso.refl (E.obj (C.obj M))) =
    referenceMap P' C' a' (Iso.refl (C'.obj M)) ⋙
      referenceMap Q' E' b' (eqToIso (Functor.congr_obj c M).symm) := by
  let l : (P ⋙ Q) ⋙ t = r ⋙ (C ⋙ E) :=
    (congrArg (fun H => P ⋙ H) b).trans (congrArg (fun H => H ⋙ E) a)
  let d : (P' ⋙ Q') ⋙ t = r ⋙ (C' ⋙ E') :=
    (congrArg (fun H => P' ⋙ H) b').trans (congrArg (fun H => H ⋙ E') a')
  rw [referenceMap_comp P Q C E a b l, referenceMap_comp P' Q' C' E' a' b' d]
  simp only [Functor.mapIso_refl, Iso.refl_trans]
  apply referenceMap_congr_both p c
  simp

end SHIGURE.SemanticChanges.OriginalPartII
