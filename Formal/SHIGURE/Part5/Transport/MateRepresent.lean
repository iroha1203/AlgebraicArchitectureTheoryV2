import Formal.SHIGURE.Part5.Transport.MateCanonical
import Formal.SHIGURE.Part5.Transport.MateBase

/-!
# 設定15.1　混合底の代表の選択

## Implementation notes

選んだ四つの随伴の右辺が命題14.6c の制限関手と一致するとき、その選択から作った mate を底圏の比較へ移す。
-/

open CategoryTheory CategoryTheory.Functor
universe u
noncomputable section
namespace SHIGURE.Transport.Beck
open Multilinear.Mixed
open Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {A B C E F G : Base k}
  (p : A ⟶ B) (q : A ⟶ C) (s : B ⟶ E) (t : C ⟶ E)

/-- 二経路で制限の順序を逆にした可換式。 -/
theorem mixed_reverse (h : p ≫ s = q ≫ t) : pull t ⋙ pull q = pull s ⋙ pull p :=
  (pull_comp q t).trans ((congrArg pull h.symm).trans (pull_comp p s).symm)

/-- 代表による表示で作った mate と、底圏の射から得た mate との整合。 -/
theorem mixed_change (h : p ≫ s = q ≫ t)
    {P : Fiber A ⥤ Fiber B} {Q : Fiber A ⥤ Fiber C}
    {S : Fiber B ⥤ Fiber E} {T : Fiber C ⥤ Fiber E}
    {R : Fiber B ⥤ Fiber A} {H : Fiber C ⥤ Fiber A}
    {V : Fiber E ⥤ Fiber B} {U : Fiber E ⥤ Fiber C}
    (a : P ⊣ R) (b : Q ⊣ H) (c : S ⊣ V) (d : T ⊣ U)
    (i : R = pull p) (j : H = pull q) (k' : V = pull s) (l : U = pull t)
    (e : U ⋙ H = V ⋙ R) :
    (eqToHom i ◫ (canonical b (adj q) j).hom) ≫ mixedMap p q s t h =
      generated a d (canonical (b.comp d) (a.comp c) e) ≫
        ((canonical c (adj s) k').hom ◫ eqToHom l) := by
  change _ ≫ generated (adj p) (adj t) (mixedIso p q s t h) = _
  rw [mixedIso_eq_canonical]
  exact canonical_change a d (adj p) (adj t) b c (adj q) (adj s) i j k' l e
    (mixed_reverse p q s t h)

end SHIGURE.Transport.Beck
