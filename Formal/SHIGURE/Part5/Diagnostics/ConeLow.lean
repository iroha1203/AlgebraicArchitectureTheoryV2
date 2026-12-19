import Formal.SHIGURE.Part5.Diagnostics.ConeLong
import Formal.SHIGURE.Part5.Diagnostics.ConeShorten

/-!
# 第16章 §16.2　写像錐の低次数の短完全列

## Implementation notes

長完全列の四つの射に対し、最初の余核と最後の核を取る。次数の表示を戻してから短縮し、符号を固定する。
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Preadditive HomologicalComplex CochainComplex
noncomputable section
namespace SHIGURE.Diagnostic.Cone
variable {C : Type*} [Category* C] [Abelian C]
  {D E : CochainComplex C ℤ} (F : D ⟶ E)

/-- §16.2 の余核・錐のコホモロジー・核からなる短複体。 -/
def low (n : ℤ) : ShortComplex C :=
  reduced (homologyMap F n) (homologyMap (mappingCone.inr F) n)
    (homologyMap (proj F) n ≫ (shiftH D n (n+1) rfl).hom) (homologyMap F (n+1))
    (long_exact₁ F n).choose (long_exact₂ F n).choose (long_exact₃ F n).choose

/-- §16.2 の低次数と同じ短完全列は任意の整数次数で成立する。 -/
theorem low_short (n : ℤ) : (low F n).ShortExact :=
  reduced_short _ _ _ _ _ _ _ (long_exact₁ F n).choose_spec (long_exact₂ F n).choose_spec
    (long_exact₃ F n).choose_spec

/-- §16.2 の左項は元の比較の誘導射の余核。 -/
theorem low_left (n : ℤ) : (low F n).X₁ = cokernel (homologyMap F n) := rfl

/-- §16.2 の中項は錐のコホモロジー。 -/
theorem low_middle (n : ℤ) : (low F n).X₂ = (mappingCone F).homology n := rfl

/-- §16.2 の右項は次の次数の誘導射の核。 -/
theorem low_right (n : ℤ) : (low F n).X₃ = kernel (homologyMap F (n+1)) := rfl

/-- §16.2 の短完全列の左射は錐への包含の誘導射を余核に降ろす。 -/
theorem π_low_f (n : ℤ) : cokernel.π (homologyMap F n) ≫ (low F n).f =
    homologyMap (mappingCone.inr F) n :=
  π_reduced_f _ _ _ _ _ _ _

/-- §16.2 の短完全列の右射は錐からの射影をシフト同型に沿って核に制限する。 -/
theorem low_g_ι (n : ℤ) : (low F n).g ≫ kernel.ι (homologyMap F (n+1)) =
    homologyMap (proj F) n ≫ (shiftH D n (n+1) rfl).hom :=
  reduced_g_ι _ _ _ _ _ _ _

/-- §16.2 の二本の短完全列。次数 0 と次数 1 を同じ比較に対して取る。 -/
theorem low_zero_one : (low F 0).ShortExact ∧ (low F 1).ShortExact :=
  ⟨low_short F 0, low_short F 1⟩

end SHIGURE.Diagnostic.Cone
