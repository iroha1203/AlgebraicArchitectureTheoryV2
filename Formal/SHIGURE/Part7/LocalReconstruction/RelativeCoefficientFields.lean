import Formal.SHIGURE.Part7.LocalReconstruction.RelativeComparisonFields

/-! # Coefficient transport over a joint base (Setting 22.4)

## Implementation notes

At each input take the category specified by the chosen mode of
Theorem 22.2 or 22.2a. At arrows and composable pairs the new fields
refer to genuine functors and natural isomorphisms. We impose the two
triangles and the pentagon in Cat, including all equality transports.
There is no extra choice for two-cells on the locally discrete base.
-/

noncomputable section

universe b h v u

namespace SHIGURE.Reconstruction.Relative.CoefficientFields

open CategoryTheory CategoryTheory.Bicategory

variable {U : Type b} [Category.{h} U]

/-- The image of a two-cell of the source is already determined by the
ordinary functor data and preservation of identity two-cells. -/
theorem family_ext (F G : Pseudofunctor (LocallyDiscrete U) Cat.{v,u})
    (p : F.toPrefunctor = G.toPrefunctor)
    (i : HEq F.mapId G.mapId)
    (c : HEq (@F.mapComp) (@G.mapComp)) : F = G := by
  rcases F with ⟨⟨⟨d, m⟩, id, co⟩, iF, cF, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨e, n⟩, id', co'⟩, iG, cG, _, _, _, _, _⟩
  change d = e at p
  subst e
  have h : @m = @n := by
    funext a b f g q
    obtain rfl := LocallyDiscrete.eq_of_hom q
    rw [Subsingleton.elim q (𝟙 f)]
    exact (id f).trans (id' f).symm
  subst n
  cases i
  cases c
  rfl

/-- All coefficient functors, prior to testing coherence. -/
abbrev Maps (X : U → Cat.{v,u}) := ∀ (a b : U) (_ : a ⟶ b), X a ⟶ X b

variable {X : U → Cat.{v,u}}

/-- The unit and compositor comparisons, in the direction used by Part 6. -/
abbrev Cells (p : Maps X) :=
  (∀ a, p a a (𝟙 a) ≅ 𝟙 (X a)) ×
    (∀ (a b c : U) (f : a ⟶ b) (g : b ⟶ c), p a c (f ≫ g) ≅ p a b f ≫ p b c g)

/-- The coherence tests on the three levels of the coefficient specification. -/
structure Valid (p : Maps X) (e : Cells p) : Prop where
  /-- The comparison along three arrows is independent of grouping. -/
  assoc {a b c d : U} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    (e.2 a c d (f ≫ g) k).hom ≫
      (e.2 a b c f g).hom ▷ p c d k ≫ (α_ (p a b f) (p b c g) (p c d k)).hom ≫
      p a b f ◁ (e.2 b c d g k).inv ≫ (e.2 a b d f (g ≫ k)).inv = eqToHom (by simp)
  /-- Inserting the identity at the source commutes with the specified unit. -/
  left {a b : U} (f : a ⟶ b) :
    (e.2 a a b (𝟙 a) f).hom ≫ (e.1 a).hom ▷ p a b f ≫ (λ_ (p a b f)).hom =
      eqToHom (by simp)
  /-- Inserting the identity at the target commutes with the specified unit. -/
  right {a b : U} (f : a ⟶ b) :
    (e.2 a b b f (𝟙 b)).hom ≫ p a b f ◁ (e.1 b).hom ≫ (ρ_ (p a b f)).hom =
      eqToHom (by simp)

/-- Recover the action from the declared functors and the checked comparisons. -/
def assemble (p : Maps X) (e : Cells p) (s : Valid p e) :
    Pseudofunctor (LocallyDiscrete U) Cat.{v,u} :=
  LocallyDiscrete.mkPseudofunctor X (fun f => p _ _ f) e.1 (fun f g => e.2 _ _ _ f g)
    s.assoc s.left s.right

/-- Every model family yields a valid test result, even for nontrivial units. -/
theorem valid_read (M : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}) :
    Valid (X := fun a : U => M.obj ⟨a⟩) (fun _ _ f => M.map f.toLoc)
      (fun a => M.mapId ⟨a⟩, fun _ _ _ f g => M.mapComp f.toLoc g.toLoc) where
  assoc f g k := (M.map₂_associator f.toLoc g.toLoc k.toLoc).symm.trans
    (M.toPrelaxFunctor.map₂_eqToHom _ _ (by simp))
  left f := (M.map₂_left_unitor f.toLoc).symm.trans
    (M.toPrelaxFunctor.map₂_eqToHom _ _ (by simp))
  right f := (M.map₂_right_unitor f.toLoc).symm.trans
    (M.toPrelaxFunctor.map₂_eqToHom _ _ (by simp))

/-- No faithfulness, strictness or invertibility assumption on a transport
functor is needed for either round trip. -/
def equivalence (U : Type b) [Category.{h} U] :
    (Σ X : U → Cat.{v,u}, Σ p : Maps X, {e : Cells p // Valid p e}) ≃
      Pseudofunctor (LocallyDiscrete U) Cat.{v,u} where
  toFun s := assemble s.2.1 s.2.2.val s.2.2.property
  invFun M := ⟨fun a => M.obj ⟨a⟩, fun _ _ f => M.map f.toLoc,
    (fun a => M.mapId ⟨a⟩, fun _ _ _ f g => M.mapComp f.toLoc g.toLoc), valid_read M⟩
  left_inv _ := rfl
  right_inv M := family_ext _ M rfl HEq.rfl HEq.rfl

end SHIGURE.Reconstruction.Relative.CoefficientFields
