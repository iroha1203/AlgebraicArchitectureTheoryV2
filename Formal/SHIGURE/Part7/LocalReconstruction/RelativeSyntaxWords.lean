import Formal.SHIGURE.Part3.ConstrainedChanges.RulePseudofunctor
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows

/-! # Primitive comparison words of moving rules (Setting 22.4)

## Implementation notes

For the moving rules of Construction 20.5, Definition 8.1 specifies a unit
word and a composition word at each candidate. Reading their images in
the quotient could identify distinct choices of words. Each slot therefore
holds one arrow of the free groupoid. A finite query may inspect any finite
set of vertices, independently for each input or composable pair.

The generator squares, both triangles and the pentagon test membership
in the specified relations of the presentations. The tests work before
evaluation and allow a joint coefficient and context base with arbitrary
arrows. Evaluation on records is the separate Part 3 `RuleWordMeanings` test.
-/

noncomputable section

universe b h r u v e

namespace SHIGURE.Reconstruction.Relative.SyntaxWords

open CategoryTheory ConstrainedChanges Geometry

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  {H : U → RuleData.{r,u} S} [∀ a, Groupoid.{v} ((H a).Data S.outputType)]
  {P : ∀ a, RulePresentation.{r,u,v,e} (H a)} (L : RuleFamilyTransport P)

/-- Setting 22.4. Assemble the comparison words for the given primitive
transport by checking the five families of relations of Definition 8.1
on the independent vertex entries. -/
def rows : Rows (RuleComparisonWords L) :=
  let units := Rows.family fun a : U =>
    Rows.entries fun x : FreeRuleGroupoid (P a).graph => (L.freeMap (𝟙 a)).obj x ⟶ x
  let comps := Rows.family fun a : U => Rows.family fun b => Rows.family fun c =>
    Rows.family fun f : a ⟶ b => Rows.family fun g : b ⟶ c =>
      Rows.entries fun x : FreeRuleGroupoid (P a).graph =>
        (L.freeMap (f ≫ g)).obj x ⟶ (L.freeMap g).obj ((L.freeMap f).obj x)
  ((units.pair comps).check fun t =>
    let unit := t.1
    let comp := fun {a b c : U} (f : a ⟶ b) (g : b ⟶ c) => t.2 a b c f g
    (∀ (a : U) {x y : RuleVertex (P a).graph} (m : x ⟶ y),
      let k := Quiver.FreeGroupoid.of (RuleVertex (P a).graph)
      (P a).relation ((L.freeMap (𝟙 a)).map (k.map m) ≫ unit a (k.obj y))
        (unit a (k.obj x) ≫ k.map m)) ∧
    (∀ {a b c : U} (f : a ⟶ b) (g : b ⟶ c) {x y : RuleVertex (P a).graph} (m : x ⟶ y),
      let k := Quiver.FreeGroupoid.of (RuleVertex (P a).graph)
      (P c).relation ((L.freeMap (f ≫ g)).map (k.map m) ≫ comp f g (k.obj y))
        (comp f g (k.obj x) ≫ (L.freeMap g).map ((L.freeMap f).map (k.map m)))) ∧
    (∀ {a b : U} (f : a ⟶ b) (x : FreeRuleGroupoid (P a).graph),
      (P b).relation (comp (𝟙 a) f x ≫ (L.freeMap f).map (unit a x))
        (eqToHom (congrArg (fun k : a ⟶ b => (L.freeMap k).obj x) (Category.id_comp f)))) ∧
    (∀ {a b : U} (f : a ⟶ b) (x : FreeRuleGroupoid (P a).graph),
      (P b).relation (comp f (𝟙 b) x ≫ unit b ((L.freeMap f).obj x))
        (eqToHom (congrArg (fun k : a ⟶ b => (L.freeMap k).obj x) (Category.comp_id f)))) ∧
    (∀ {a b c d : U} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d)
        (x : FreeRuleGroupoid (P a).graph),
      (P d).relation (comp (f ≫ g) k x ≫ (L.freeMap k).map (comp f g x))
        (eqToHom (congrArg (fun m : a ⟶ d => (L.freeMap m).obj x) (Category.assoc f g k)) ≫
          comp f (g ≫ k) x ≫ comp g k ((L.freeMap f).obj x)))).pack
    { toFun := fun t =>
        { unit := t.val.1
          comp := fun f g => t.val.2 _ _ _ f g
          unit_edge := t.property.1
          comp_edge := t.property.2.1
          left_triangle := t.property.2.2.1
          right_triangle := t.property.2.2.2.1
          pentagon := t.property.2.2.2.2 }
      invFun := fun W => ⟨(W.unit, fun _ _ _ f g => W.comp f g),
        W.unit_edge, W.comp_edge, W.left_triangle, W.right_triangle, W.pentagon⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The reconstructed unit at one candidate is the chosen word of Definition 8.1. -/
theorem unit_entry (t : (rows L).Data) (a : U) (x : FreeRuleGroupoid (P a).graph) :
    ((rows L).assemble t).unit a x = (t.val.1 a).value x := rfl

/-- Assembly in Setting 22.4 recovers the free word for each composable pair at this vertex. -/
theorem comp_entry (t : (rows L).Data) {a b c : U} (f : a ⟶ b) (g : b ⟶ c)
    (x : FreeRuleGroupoid (P a).graph) :
    ((rows L).assemble t).comp f g x = (t.val.2 a b c f g).value x := rfl

/-- Reading the unit in Setting 22.4 gives the same word on every support containing the vertex. -/
theorem read_unit_entry (W : RuleComparisonWords L) (a : U)
    (F : Finset (FreeRuleGroupoid (P a).graph)) (x) (hx : x ∈ F) :
    (((rows L).assemble.symm W).val.1 a).entry F x hx = W.unit a x :=
  ((((rows L).assemble.symm W).val.1 a).value_eq F x hx).symm

/-- Reading the compositor in Setting 22.4 retains the chosen word on every such support. -/
theorem read_comp_entry (W : RuleComparisonWords L) {a b c : U} (f : a ⟶ b) (g : b ⟶ c)
    (F : Finset (FreeRuleGroupoid (P a).graph)) (x) (hx : x ∈ F) :
    (((rows L).assemble.symm W).val.2 a b c f g).entry F x hx = W.comp f g x :=
  ((((rows L).assemble.symm W).val.2 a b c f g).value_eq F x hx).symm

/-- For a commuting coefficient and context square in Definition 8.1, the specified
interchange relation can use different finite supports for its two compositors.
The image of the word then agrees with the reconstructed comparison in the quotient. -/
theorem interchange_relation (t : (rows L).Data) {a b c d : U} (f : a ⟶ b) (g : b ⟶ d)
    (i : a ⟶ c) (j : c ⟶ d) (comm : f ≫ g = i ≫ j)
    (F G : Finset (FreeRuleGroupoid (P a).graph)) (x) (hx : x ∈ F) (hy : x ∈ G)
    (word : (L.freeMap g).obj ((L.freeMap f).obj x) ⟶ (L.freeMap j).obj ((L.freeMap i).obj x))
    (specified : (P d).relation word
      (inv ((t.val.2 a b d f g).entry F x hx) ≫
        eqToHom (congrArg (fun m : a ⟶ d => (L.freeMap m).obj x) comm) ≫
          (t.val.2 a c d i j).entry G x hy)) :
    let W := (rows L).assemble t
    (CategoryTheory.Quotient.functor (P d).relation).map word =
      (W.compIso f g).inv.app ⟨x⟩ ≫
        eqToHom (congrArg (fun m : a ⟶ d => (L.syntaxMap m).obj ⟨x⟩) comm) ≫
          (W.compIso i j).hom.app ⟨x⟩ := by
  rw [← (t.val.2 a b d f g).value_eq F x hx, ← (t.val.2 a c d i j).value_eq G x hy,
    ← comp_entry L t f g x, ← comp_entry L t i j x] at specified
  exact ((rows L).assemble t).interchange_relation f g i j comm x word specified

end SHIGURE.Reconstruction.Relative.SyntaxWords
