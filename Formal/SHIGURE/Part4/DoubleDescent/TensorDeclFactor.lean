import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclField

/-!
# Maps of tensor domains in Setting 10.1

## Implementation notes

Recover the domain map from preservation of a guarded declaration.
Monicity makes the choice unique, so no extra component is needed in
the carrier maps of Definition 10.2. For a relation, terminality of the
zero module removes the value equation.
-/

noncomputable section
namespace SHIGURE.TensorDecl
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DeclarationContext.Selected DeclFields
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {d : Declaration P} {S : Scheme.{u}}
  {X Y Z : Family (QC S) (scope d)} {f : Maps X Y} {g : Maps Y Z}

section Guarded
variable {F G : (SortName (scope d) → QC S) ⥤ S.Modules}
  {a : (guarded S d F G).Value X} {b : (guarded S d F G).Value Y}
  {c : (guarded S d F G).Value Z}

/-- The linear map on the specified domain induced by a preserving family. -/
def factor (h : (guarded S d F G).Pres a b f) : a.domain.obj ⟶ b.domain.obj :=
  Classical.choose h

/-- The domain square identifies the restriction of the input map. -/
theorem factor_incl (h : (guarded S d F G).Pres a b f) :
    a.incl ≫ F.map (slotsMap f) = factor h ≫ b.incl :=
  (Classical.choose_spec h).1

/-- The same restriction preserves the partial value in Setting 10.1. -/
theorem factor_value (h : (guarded S d F G).Pres a b f) :
    a.value ≫ G.map (slotsMap f) = factor h ≫ b.value :=
  (Classical.choose_spec h).2

/-- The inclusion square alone determines the map recovered by `factor`. -/
theorem factor_unique (h : (guarded S d F G).Pres a b f) (k : a.domain.obj ⟶ b.domain.obj)
    (hk : a.incl ≫ F.map (slotsMap f) = k ≫ b.incl) : factor h = k := by
  letI := b.mono
  exact (cancel_mono b.incl).mp ((factor_incl h).symm.trans hk)

/-- Identity maps of carriers induce identities on the specified domains. -/
theorem factor_id (a : (guarded S d F G).Value X) :
    factor ((guarded S d F G).identity a) = 𝟙 a.domain.obj := by
  refine factor_unique ((guarded S d F G).identity a) _ ?_
  change a.incl ≫ F.map (𝟙 (slots X)) = _
  simp

/-- Domain maps compose along all preserving families in Definition 10.2. -/
theorem factor_comp (h : (guarded S d F G).Pres a b f) (k : (guarded S d F G).Pres b c g) :
    factor ((guarded S d F G).compose h k) = factor h ≫ factor k := by
  refine factor_unique ((guarded S d F G).compose h k) _ ?_
  change a.incl ≫ F.map (slotsMap f ≫ slotsMap g) = _
  rw [F.map_comp, ← Category.assoc, factor_incl h, Category.assoc, factor_incl k,
    Category.assoc]

end Guarded

variable {Γ : List (SortName (scope d))}

/-- A relation in Setting 10.1 carries a unique map to the zero module. -/
theorem relation_value_unique (a : (relation S d Γ).Value X) (v : a.domain.obj ⟶ 0) :
    a.value = v :=
  (isZero_zero S.Modules).eq_of_tgt _ _

/-- Preservation of a tensor relation is exactly factorization through its inclusion. -/
theorem relation_pres_iff (a : (relation S d Γ).Value X) (b : (relation S d Γ).Value Y)
    (f : Maps X Y) :
    (relation S d Γ).Pres a b f ↔
      ∃ k : a.domain.obj ⟶ b.domain.obj, a.incl ≫ (inputs S Γ).map (slotsMap f) = k ≫ b.incl := by
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk, (isZero_zero S.Modules).eq_of_tgt _ _⟩

end SHIGURE.TensorDecl
