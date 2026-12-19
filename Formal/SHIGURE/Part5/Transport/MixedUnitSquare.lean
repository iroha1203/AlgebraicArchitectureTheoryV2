import Formal.SHIGURE.Part5.Transport.MixedRename

/-!
# 命題14.6c　逆関手と随伴の正方形

## Implementation notes

再添字づけを両側逆の関手として扱う。右への引き戻しが縦の随伴の単位を
保つ場合、左の正方形から得る等式は合成随伴の比較を与える。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {C D E T : Type*} [Category* C] [Category* D] [Category* E] [Category* T]
    {F : C ⥤ D} {G : D ⥤ C} {H : E ⥤ T} {I : T ⥤ E}
    {P : C ⥤ E} {U : E ⥤ C} {Q : D ⥤ T} {V : T ⥤ D}
    (l : F ⋙ G = 𝟭 C) (r : G ⋙ F = 𝟭 D)
    (m : H ⋙ I = 𝟭 E) (n : I ⋙ H = 𝟭 T) (a : P ⊣ U) (d : Q ⊣ V)
    (e : F ⋙ Q = P ⋙ H) (h : I ⋙ U = V ⋙ G)

/-- 逆関手による随伴の単位を計算する。 -/
theorem inverse_unit (X : C) :
    (inverseAdjunction l r).unit.app X = eqToHom (Functor.congr_obj l.symm X) := by
  change (eqToHom l.symm).app X = _
  rw [eqToHom_app]

/-- 縦の随伴の単位を保存する右の交換から、左の比較を同定する。 -/
theorem inverse_square (k : ∀ Y, (U.obj (P.obj (G.obj Y))) = G.obj (V.obj (Q.obj Y)))
    (s : ∀ Y, G.map (d.unit.app Y) = a.unit.app (G.obj Y) ≫ eqToHom (k Y)) :
    eqToIso e = canonical ((inverseAdjunction l r).comp d)
      (a.comp (inverseAdjunction m n)) h.symm := by
  apply canonical_ext
  intro X
  rw [Adjunction.comp_unit_app,Adjunction.comp_unit_app,s,inverse_unit,inverse_unit]
  have z := a.unit.naturality (eqToHom (Functor.congr_obj l.symm X))
  rw [Functor.id_map,eqToHom_map] at z
  dsimp only [Functor.comp_obj,Functor.id_obj] at z
  simp only [eqToIso.hom,eqToHom_app,eqToHom_map,Category.assoc,eqToHom_trans]
  rw [← Category.assoc,z,Category.assoc,eqToHom_trans]

end SHIGURE.Transport.Multilinear.Mixed
