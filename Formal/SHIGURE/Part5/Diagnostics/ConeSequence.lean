import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence

/-!
# 第16章 §16.2　写像錐の短完全列

## Implementation notes

Mathlib の写像錐の第二成分が本文の第一成分である。符号を合わせるためシフトへの射影を直接使う。
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Preadditive HomologicalComplex CochainComplex
noncomputable section
namespace SHIGURE.Diagnostic.Cone
variable {C : Type*} [Category* C] [Abelian C]
  {D E : CochainComplex C ℤ} (F : D ⟶ E)

/-- 第16章 §16.2 の写像錐からシフトへの射影。シフトの微分は符号が逆になる。 -/
def proj : mappingCone F ⟶ D⟦(1 : ℤ)⟧ where
  f i := (mappingCone.fst F).1.v i (i+1) rfl
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simpa only [shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul,
      comp_neg, neg_comp] using
      (mappingCone.d_fst_v F i (i+1) (i+1+1) rfl rfl).symm

/-- 第16章 §16.2 の標準包含と射影から作る短複体。 -/
def sequence : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (mappingCone.inr F) (proj F)
    (HomologicalComplex.hom_ext _ _ fun i => mappingCone.inr_f_fst_v F i (i+1) rfl)

/-- 第16章 §16.2 の各次数の分裂。複体としての分裂は要求しない。 -/
def split (i : ℤ) : ((sequence F).map (eval C (ComplexShape.up ℤ) i)).Splitting where
  r := (mappingCone.snd F).v i i (add_zero i)
  s := (mappingCone.inl F).v (i+1) i (by simp)
  f_r := mappingCone.inr_f_snd_v F i
  s_g := mappingCone.inl_v_fst_v F (i+1) i rfl
  id := (add_comm _ _).trans (mappingCone.id_X F i (i+1) rfl)

/-- 第16章 §16.2 の任意のアーベル圏での写像錐の短完全列。 -/
theorem short : (sequence F).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun i => (split F i).shortExact)

/-- 第16章 §16.2 の写像錐の各成分。本文の順に二項直和へ移す。 -/
def coordinates (i : ℤ) :
    (mappingCone F).X i ≅ E.X i ⊞ D.X (i+1) :=
  (split F i).isoBinaryBiproduct

end SHIGURE.Diagnostic.Cone
