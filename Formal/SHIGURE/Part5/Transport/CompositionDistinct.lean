import Formal.SHIGURE.Part5.Transport.CompositionAdmitted
import Formal.SHIGURE.Part5.Transport.SolutionRuleTest
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Card

/-!
# 定理14.10　共通の固定対象を持たない合成可能な対

## Implementation notes

一、二、三点集合の間の二つの写像を順に適用する。
二つの記録で始域同士も終域同士も同型にならない。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
  SHIGURE.Transport.Solution SHIGURE.Transport.Solution.BitRules
noncomputable section
namespace SHIGURE.Transport.Composition.Distinct

/-- ビットで二つの異なる変更を区別する。 -/
def edges : Discrete Bool ⥤ ChangeGroupoid (Type) :=
  Discrete.functor fun b =>
    if b then change _ (asHom (fun x : Fin 2 => x.castSucc))
    else change _ (asHom (fun x : Fin 1 => x.castSucc))

/-- 生記録のビットを変更に送る。 -/
def display : AdmissibleGroupoid data (rules id).Q ⥤ ChangeGroupoid (Type) :=
  (ObjectProperty.ι _ ⋙ edges)

/-- 記録を変えずに輸送する場合の比較。 -/
def square : (reading id).admitted ⋙ display ≅ display ⋙ mapChanges (𝟭 _) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp]
    change edges.map ((reading id).raw.map f.hom) = edges.map f.hom
    exact congrArg edges.map (Subsingleton.elim _ _))

/-- 異なる二記録を中間の二点集合で貼る。 -/
def pair : Pair display :=
  ⟨⟨Discrete.mk false,Set.mem_univ (Discrete.mk false)⟩,
    ⟨Discrete.mk true,Set.mem_univ (Discrete.mk true)⟩,Iso.refl _⟩

/-- どちらの端を固定しても共通の固定対象は取れない。 -/
theorem no_shared (p : EndpointChoice) (a : ModelGroupoid (Type)) :
    ¬ Nonempty ((((display ⋙ p.functor _).obj pair.fst) ≅ a) ×
      (((display ⋙ p.functor _).obj pair.snd) ≅ a)) := by
  rintro ⟨i,j⟩
  have e := (i ≪≫ j.symm).hom.iso
  cases p
  · change Fin 1 ≅ Fin 2 at e
    have h := Fintype.card_congr e.toEquiv
    simp at h
  · change Fin 2 ≅ Fin 3 at e
    have h := Fintype.card_congr e.toEquiv
    simp at h

/-- 任意の許容記録に対する比較はこの二段の証人と順序も保つ。 -/
theorem keeps :
    witnesses (rules id) ((multiply display ⋙ joinedMap _ _ square).obj pair) =
      witnesses (rules id) ((both _ _ square ⋙ multiply display).obj pair) ∧
    witnesses (rules id) ((both _ _ square ⋙ multiply display).obj pair) =
      ((Discrete.mk true,Discrete.mk true),(Discrete.mk false,Discrete.mk false)) :=
  ⟨(witnesses_agree (reading id) _ square pair).1,rfl⟩

end SHIGURE.Transport.Composition.Distinct
