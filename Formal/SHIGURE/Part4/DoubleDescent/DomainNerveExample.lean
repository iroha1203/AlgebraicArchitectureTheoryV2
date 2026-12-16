import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveCompare
import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveDiagonal
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsExample

/-! # The actual unit test for a nullary relation and a partial constant -/

noncomputable section
namespace SHIGURE.DomainCover.Nerve.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorDomains TensorDomains.Example
  TensorMono.Example
universe u v w t a b c d

/-- Negate the original line while fixing the domains of both nullary symbols. -/
private def sign : LinearArrow (full 0) (full 0) where
  base := ObjectProperty.homMk {
    onSort := fun _ => (-𝟙 line)
    preservesTotal := fun t => nomatch t
    preservesQuantity := fun q => nomatch q }
  onDomain _ := 𝟙 line
  comm d := by
    rw [full_inclusion]
    cases d <;> rfl
  preserves t := by
    unfold full
    rw [ofDomains_value]
    exact (Category.id_comp _).trans zero_comp.symm

/-- The sign is involutive. -/
private theorem sign_twice : extend sign ≫ extend sign = 𝟙 _ := by
  apply read_injective
  apply LinearArrow.ext
  apply ObjectProperty.hom_ext
  apply RealizationFamilies.SchemeTensorStructure.Hom.ext
  intro s
  change -𝟙 line ≫ (-𝟙 line) = 𝟙 line
  simp

/-- The global section one detects the nonidentity on the original carrier. -/
theorem sign_example : ∃ e : full 0 ≅ full 0, e.hom ≠ 𝟙 _ := by
  refine ⟨⟨extend sign, extend sign, sign_twice, sign_twice⟩, fun h => ?_⟩
  have n := congrArg (fun m => m.hom.hom.onSort (Sum.inl ())) h
  change -𝟙 line = 𝟙 line at n
  let test := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom
  have bad := congrArg (fun m : line ⟶ line =>
    test (m.val.app (Opposite.op ⊤) (1 : Γ(Spec (CommRingCat.of ℤ), ⊤)))) n
  change test (-1) = test 1 at bad
  norm_num [test] at bad

variable (C : SchemeDescent.FppfCover.{0,v} (Spec (CommRingCat.of ℤ)))

/-- On any cover the canonical transition passes. Inserting the sign at
the source of each transition violates the diagonal condition. -/
theorem unit_contrast :
    let A := ((compare sig C).obj (full 0)).obj
    coherent sig C A ∧ ∃ e : A.obj ≅ A.obj, ¬ coherent sig C (alter sig C A e) := by
  intro A
  obtain ⟨e,h⟩ := sign_example
  let F := compare sig C
  let g := (F ⋙ (coherent sig C).ι ⋙ Transition.forget _ _).mapIso e
  have u := (F.obj (full 0)).property
  letI := compare_equiv sig C
  refine ⟨u,g,fun k => h (F.map_injective ?_)⟩
  rw [F.map_id]
  apply ObjectProperty.hom_ext
  apply Transition.hom_ext
  exact alter_eq_id sig C A g u k

/-- The comparison also recovers the noninvertible collapse. -/
theorem collapse_contrast :
    ¬ IsIso ((compare sig C).map (extend collapse)) := by
  letI := compare_equiv sig C
  intro h
  exact collapse_not_iso (isIso_of_reflects_iso _ (compare sig C))

end SHIGURE.DomainCover.Nerve.Example
