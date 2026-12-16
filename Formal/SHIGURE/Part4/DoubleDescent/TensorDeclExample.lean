import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclRules
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsExample

/-! # Partial constants on the actual tensor unit of Spec ℤ -/

noncomputable section
namespace SHIGURE.TensorDecl
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

namespace Example
open TensorMono.Example

/-- The relation and partial constant of the coefficient descent example. -/
def presentation : PrimitivePresentation where
  signature := TensorDomains.Example.sig
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived i := nomatch i

/-- The partial operation in the presentation. -/
abbrev symbol : Declaration presentation := .partialOp ()

/-- Its profile in its own generated context. -/
abbrev profile := (signature (scope symbol)).partialArity
  ⟨(), DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩

/-- Use the same quasi-coherent rank-one sheaf for the output and domain. -/
abbrev unit : QC (Spec (CommRingCat.of ℤ)) :=
  ⟨line, unitModule_isQuasiCoherent _⟩

/-- All retained carriers of this declaration. -/
abbrev labels : Family (QC (Spec (CommRingCat.of ℤ))) (scope symbol) :=
  fun _ _ => unit

/-- Both values are defined on the full tensor unit. -/
def marked (f : line ⟶ line) : (partialOp _ symbol profile).Value labels :=
  ⟨unit, 𝟙 line, mono_contrast.1, f⟩

/-- The same domain allows two values. An identity on labels must keep the value. -/
theorem contrast :
    (partialOp _ symbol profile).Pres (marked (𝟙 line)) (marked (𝟙 line)) (fun _ _ => 𝟙 _) ∧
    ¬ (partialOp _ symbol profile).Pres (marked (𝟙 line)) (marked 0) (fun _ _ => 𝟙 _) := by
  refine ⟨(partialOp _ symbol profile).identity _, fun h => ?_⟩
  obtain ⟨k, _, v⟩ := h
  change 𝟙 line ≫ 𝟙 line = k ≫ (0 : line ⟶ line) at v
  exact nonzero (by simpa using v)

/-- Keep the relation full and change only the partial value. -/
def data (f : line ⟶ line) : DeclFields.Model (rules (Spec (CommRingCat.of ℤ)) presentation)
    (DeclarationContext.full presentation) where
  carrier _ _ := unit
  value d _ := by
    cases d with
    | sort _ => exact PUnit.unit
    | total t => exact nomatch t
    | partialOp p => cases p; exact marked f
    | relation r => cases r; exact ⟨unit, 𝟙 line, mono_contrast.1, 0⟩
    | quantity q => exact nomatch q
    | law l => exact nomatch l

/-- The zero map preserves the full relation and sends the specified nonzero
partial constant to zero. -/
def collapse : data (𝟙 line) ⟶ data 0 where
  app _ _ := ObjectProperty.homMk (0 : line ⟶ line)
  pres d _ := by
    cases d with
    | sort _ => trivial
    | total t => exact nomatch t
    | partialOp p =>
      cases p
      exact ⟨𝟙 line, rfl, rfl⟩
    | relation r =>
      cases r
      exact ⟨𝟙 line, rfl, (isZero_zero _).eq_of_tgt _ _⟩
    | quantity q => exact nomatch q
    | law l => exact nomatch l

/-- Recovery from every declaration cover includes this noninvertible arrow. -/
theorem recovered (K : DeclarationCover (DeclarationContext.full presentation)) :
    assemble (rules _ presentation) K ((comparison (rules _ presentation) K).map collapse) =
      collapse ∧ ¬ IsIso collapse := by
  constructor
  · apply (comparison (rules _ presentation) K).map_injective
    apply Inclusion.Data.ext
    intro i
    exact assemble_piece _ _ _ _
  · intro h
    have e := congrArg (fun m : data (𝟙 line) ⟶ data (𝟙 line) =>
      (m.app () (Set.mem_univ _)).hom) (IsIso.hom_inv_id collapse)
    change (0 : line ⟶ line) ≫ _ = 𝟙 line at e
    exact nonzero (e.symm.trans zero_comp)

end Example
end SHIGURE.TensorDecl
