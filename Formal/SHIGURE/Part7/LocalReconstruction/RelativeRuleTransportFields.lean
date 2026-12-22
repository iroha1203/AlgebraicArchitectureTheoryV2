import Formal.SHIGURE.Part3.ConstrainedChanges.RulePseudofunctor
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeComparisonFields

/-! # Independent tables for moving rules (Setting 22.4)

## Implementation notes

Transport on all records precedes restriction to admissible records. The
unit and compositor have both arrow slots, and need not be identities.
After testing each functor and natural isomorphism separately we check
the predicate on objects, both triangles and the pentagon at every record.
This also covers base arrows that are not invertible.
-/

noncomputable section

universe b h r u v

namespace SHIGURE.Reconstruction.Relative.TransportFields

open CategoryTheory ConstrainedChanges Geometry

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  (H : U → RuleData.{r,u} S) [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]

/-- The maps on all records, before imposing admissibility. -/
abbrev Maps := ∀ (a b : U) (_ : a ⟶ b),
  (H a).Data S.outputType ⥤ (H b).Data S.outputType

variable {H}

/-- The two families of comparisons required by the action on records. -/
abbrev Cells (p : Maps H) :=
  (∀ a, p a a (𝟙 a) ≅ 𝟭 ((H a).Data S.outputType)) ×
  (∀ (a b c : U) (f : a ⟶ b) (g : b ⟶ c), p a c (f ≫ g) ≅ p a b f ⋙ p b c g)

variable (Q : ∀ a, AdmissibleData (H a))

/-- Preservation of the designated subset and the three coherence tests. -/
structure Valid (p : Maps H) (e : Cells p) : Prop where
  /-- Test every admissible output, including records outside the generated syntax. -/
  preserves {a b : U} (f : a ⟶ b) (x : (H a).Data S.outputType) :
    x ∈ Q a S.outputType → (p a b f).obj x ∈ Q b S.outputType
  /-- Inserting the unit on the left gives transport along equality. -/
  left_triangle {a b : U} (f : a ⟶ b) (x) :
    (e.2 a a b (𝟙 a) f).hom.app x ≫ (p a b f).map ((e.1 a).hom.app x) =
      eqToHom (congrArg (fun k : a ⟶ b => (p a b k).obj x) (Category.id_comp f))
  /-- Inserting the unit on the right gives transport along equality. -/
  right_triangle {a b : U} (f : a ⟶ b) (x) :
    (e.2 a b b f (𝟙 b)).hom.app x ≫ (e.1 b).hom.app ((p a b f).obj x) =
      eqToHom (congrArg (fun k : a ⟶ b => (p a b k).obj x) (Category.comp_id f))
  /-- The two threefold transports agree after reassociation. -/
  pentagon {a b c d : U} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x) :
    (e.2 a c d (f ≫ g) k).hom.app x ≫ (p c d k).map ((e.2 a b c f g).hom.app x) =
      eqToHom (congrArg (fun m : a ⟶ d => (p a d m).obj x) (Category.assoc f g k)) ≫
        (e.2 a b d f (g ≫ k)).hom.app x ≫ (e.2 b c d g k).hom.app ((p a b f).obj x)

/-- The four tests are exactly the additional fields of the moving rule. -/
def transport : (Σ p : Maps H, {e : Cells p // Valid Q p e}) ≃ RuleRecordTransport Q where
  toFun x :=
    { map := fun f => x.1 _ _ f
      preserves := x.2.property.preserves
      unit := x.2.val.1
      comp := fun f g => x.2.val.2 _ _ _ f g
      left_triangle := x.2.property.left_triangle
      right_triangle := x.2.property.right_triangle
      pentagon := x.2.property.pentagon }
  invFun T := ⟨fun _ _ f => T.map f, (T.unit, fun _ _ _ f g => T.comp f g),
    T.preserves, T.left_triangle, T.right_triangle, T.pentagon⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Assemble the moving rule from object, arrow and inverse graphs at all inputs. -/
def rows : Rows (RuleRecordTransport Q) :=
  let p := Rows.family fun a => Rows.family fun b => Rows.family fun _ : a ⟶ b =>
    functorRows ((H a).Data S.outputType) ((H b).Data S.outputType)
  let unit := fun q : Maps H =>
    Rows.family fun a => naturalRows (q a a (𝟙 a)) (𝟭 _)
  let comp := fun q : Maps H => Rows.family fun a => Rows.family fun b =>
    Rows.family fun c => Rows.family fun f : a ⟶ b => Rows.family fun g : b ⟶ c =>
      naturalRows (q a c (f ≫ g)) (q a b f ⋙ q b c g)
  (p.next (V := fun q => {e : Cells q // Valid Q q e})
    (fun q => ((unit q).pair (comp q)).check (Valid Q q))).pack (transport Q)

/-- Each reconstructed rule acts by the specified graphs on records and comparisons. -/
theorem map_entry (t : (rows Q).Data) {a b : U} (τ : a ⟶ b) :
    ((rows Q).assemble t).map τ = (t.1 a b τ).assemble := rfl

/-- Both chosen directions of the unit are recovered. -/
theorem unit_entry (t : (rows Q).Data) (a : U) :
    ((rows Q).assemble t).unit a = (t.2.val.1 a).assemble := rfl

/-- Both chosen directions of the compositor are recovered. -/
theorem comp_entry (t : (rows Q).Data) {a b c : U} (τ : a ⟶ b) (σ : b ⟶ c) :
    ((rows Q).assemble t).comp τ σ = (t.2.val.2 a b c τ σ).assemble := rfl

/-- The object recorded in the graph itself passes the output test. -/
theorem admissible_entry (t : (rows Q).Data) {a b : U} (τ : a ⟶ b)
    {x : (H a).Data S.outputType} (hx : x ∈ Q a S.outputType) :
    (t.1 a b τ).val.objects.value x ∈ Q b S.outputType :=
  ((rows Q).assemble t).preserves τ x hx

end SHIGURE.Reconstruction.Relative.TransportFields
