import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsFull
import Formal.SHIGURE.Part1.ContextExamples
import Formal.SHIGURE.Part2.Realizations.ZariskiConstants

/-! # Two unary operations on a sheaf over the Chapter 3 cover -/

noncomputable section
namespace SHIGURE.DeclFields.Example
open AlgebraicGeometry CategoryTheory Opposite Copying Chapter3.OmittedLaw

/-- The common sort is forced by the arity of either operation. -/
theorem kept (f : Bool) :
    Declaration.sort () ∈ (scope (P := presentation) (.total f)).declarations := by
  apply (scope (P := presentation) (.total f)).closed
    (DeclarationContext.subset_closure _ (Set.mem_singleton _))
  rw [Declaration.total_dependencies]
  exact Declaration.sort_mem_sorts (List.mem_cons_self ..)

variable (S : Scheme.{0})

/-- A unary field on the retained sheaf. -/
def unary (f : Bool) : Field.{0,1,1,1} (ZariskiSheaf S) (Declaration.total (P := presentation) f) where
  Value X := X () (kept f) ⟶ X () (kept f)
  Pres a b h := a ≫ h () (kept f) = h () (kept f) ≫ b
  identity a := by rw [Category.comp_id, Category.id_comp]
  compose h k := by rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

/-- A sort has no further interpretation beyond its carrier.
The inverse Law of Chapter 3 is absent from the primitive cover. -/
def rules : Rules.{0,1,1,1} presentation (ZariskiSheaf S)
  | .total f => unary S f
  | _ => ⟨fun _ => PUnit, fun _ _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- The same sheaf and endomorphism are used for each symbol. -/
def two (e : constantCarrier S Bool ⟶ constantCarrier S Bool) : Model (rules S) withoutLaw where
  carrier _ _ := constantCarrier S Bool
  value d _ := by
    cases d with
    | total _ => exact e
    | _ => exact PUnit.unit

/-- Collapse to the first label. -/
def collapse := constantCarrierMap S (fun _ : Bool => false)

/-- The collapse preserves both identity operations. -/
def endomorphism : two S (𝟙 _) ⟶ two S (𝟙 _) where
  app _ _ := collapse S
  pres d _ := by
    cases d with
    | total _ => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | _ => trivial

/-- The collapse gives a descent arrow. It is noninvertible on a nonempty base. -/
def restricted := (comparison (rules S) primitiveCover).map (endomorphism S)

/-- Replacing one operation by the constant true operation rules out the same collapse. -/
theorem contrast [Nonempty S] (i : Bool) :
    (unary S i).Pres (X := fun _ _ => constantCarrier S Bool) (Y := fun _ _ => constantCarrier S Bool)
      (𝟙 (constantCarrier S Bool)) (𝟙 (constantCarrier S Bool)) (fun _ _ => collapse S) ∧
      ¬ (unary S i).Pres (X := fun _ _ => constantCarrier S Bool) (Y := fun _ _ => constantCarrier S Bool)
        (constantCarrierMap S (fun _ : Bool => true)) (constantCarrierMap S (fun _ : Bool => true))
        (fun _ _ => collapse S) := by
  refine ⟨(Category.id_comp _).trans (Category.comp_id _).symm, fun h => ?_⟩
  let x := LocallyConstant.const S true
  let p : S := Classical.choice inferInstance
  have he := congrArg (fun m : constantCarrier S Bool ⟶ constantCarrier S Bool =>
    (show LocallyConstant S Bool from m.val.app (op (Over.mk (𝟙 S))) x) p) h
  change false = true at he
  cases he

/-- Restricting and then gluing the collapse recovers that very endomorphism. -/
theorem recovered : assemble (rules S) primitiveCover (restricted S) = endomorphism S :=
  (existsUnique_preimage (rules S) primitiveCover (restricted S)).unique
    (Inclusion.Data.ext (assemble_piece (rules S) primitiveCover (restricted S))) rfl

/-- The restrictions form a genuine descent arrow, without becoming an isomorphism. -/
theorem not_isIso [Nonempty S] : ¬ IsIso (restricted S) := by
  intro h
  haveI : IsIso ((comparison (rules S) primitiveCover).map (endomorphism S)) := h
  have hc : IsIso (endomorphism S) :=
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
      (comparison (rules S) primitiveCover)).isIso_of_isIso_map _
  have hm := (atSort (R := rules S) () sort_covered).map_isIso (endomorphism S)
  haveI : IsIso (collapse S) := hm
  have he : collapse S ≫ collapse S = collapse S := by
    ext T x
    apply LocallyConstant.ext
    intro p
    rfl
  have hi : collapse S = 𝟙 _ := by
    apply (cancel_mono (collapse S)).mp
    rw [he, Category.id_comp]
  apply (contrast S false).2
  change _ ≫ collapse S = collapse S ≫ _
  rw [hi, Category.id_comp, Category.comp_id]

end SHIGURE.DeclFields.Example
