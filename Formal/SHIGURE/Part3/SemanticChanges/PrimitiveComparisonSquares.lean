import Formal.SHIGURE.Part3.SemanticChanges.ReindexedComparisonInterpretation

/-!
# Raw carrier squares and actual semantic comparison squares

Construction 7.5 writes its comparison symbols on the target carriers.
Theorem 7.6 identifies their commuting endpoint isomorphisms with the
isomorphisms of the semantic comma category. This file proves that
identification on every source sort, before any shared-reference argument
reduces the condition to variable sorts.

## Implementation notes

The raw condition is an independent equation between carrier maps. Its
comparison with the comma category uses the actual pullback functor's map
components, as required by Setting 7.1. Object carrier identifications alone
do not determine that action. Semantic arrows and their value-level
identifications with the raw families are explicit, allowing this result to
be used after an independent primitive-equation classification.
-/

open CategoryTheory

universe u v w t₀ t₁ h₀ h₁ d₀ d₁

namespace SHIGURE.SemanticChanges.PrimitiveComparisonSquares

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable (r₀ : StructureRule.{u,v,w,t₀,h₀,d₀} S C O₀)
variable (r₁ : StructureRule.{u,v,w,t₁,h₁,d₁} T C O₁)
variable (P : r₁.Category ⥤ r₀.Category) (σ : S.SortType → T.SortType)

/-- Construction 7.5's carrier maps on all source sorts, with independent
lawful endpoints. Shared-reference conditions can later determine some components. -/
abbrev RawCarrierFamily (A : r₀.Category) (B : r₁.Category) :=
  ∀ s : S.SortType, r₀.carrier A s ⟶ r₁.carrier B (σ s)

/-- Setting 7.1's actual pullback action on model morphisms, in the direction
of the specified object carrier identifications. -/
def PullbackCarrierMapLaw
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ) : Prop :=
  ∀ {B B' : r₁.Category} (b : B ⟶ B') (s : S.SortType),
    (P.map b).val s ≫ eqToHom (carrierEq B' s) =
      eqToHom (carrierEq B s) ≫ b.val (σ s)

variable {r₀ r₁ P σ}

/-- The actual semantic morphism has the indicated raw value on each sort.
This condition fixes values rather than assuming any comparison square. -/
def RepresentsRawFamily
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
    {A : r₀.Category} {B : r₁.Category} (h : A ⟶ P.obj B)
    (H : RawCarrierFamily r₀ r₁ σ A B) : Prop :=
  ∀ s, h.val s ≫ eqToHom (carrierEq B s) = H s

/-- The all-sort equation written in Construction 7.5, independent of the
semantic comma-category equation. -/
def RawSquare
    {A A' : r₀.Category} {B B' : r₁.Category}
    (H : RawCarrierFamily r₀ r₁ σ A B) (H' : RawCarrierFamily r₀ r₁ σ A' B')
    (a : A ≅ A') (b : B ≅ B') : Prop :=
  ∀ s, a.hom.val s ≫ H' s = H s ≫ b.hom.val (σ s)

/-- The actual core-comma Hom retains both endpoint isomorphisms and their
semantic square. Its arrow objects use the given preserving morphisms. -/
abbrev ActualCoreCommaHom
    {A A' : r₀.Category} {B B' : r₁.Category}
    (h : A ⟶ P.obj B) (h' : A' ⟶ P.obj B') :=
  (⟨⟨A, B, h⟩⟩ : Core (Comma (𝟭 r₀.Category) P)) ⟶
    (⟨⟨A', B', h'⟩⟩ : Core (Comma (𝟭 r₀.Category) P))

/-- Theorem 7.6 on all source sorts. The actual pullback map law and the
value identifications convert the independent raw equation in both directions. -/
theorem rawSquare_iff_semanticSquare
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
    (pull_map : PullbackCarrierMapLaw r₀ r₁ P σ carrierEq)
    {A A' : r₀.Category} {B B' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'}
    {H : RawCarrierFamily r₀ r₁ σ A B} {H' : RawCarrierFamily r₀ r₁ σ A' B'}
    (hH : RepresentsRawFamily carrierEq h H)
    (hH' : RepresentsRawFamily carrierEq h' H') (a : A ≅ A') (b : B ≅ B') :
    RawSquare H H' a b ↔ a.hom ≫ h' = h ≫ P.map b.hom := by
  constructor
  · intro square
    apply Subtype.ext
    funext s
    apply (cancel_mono (eqToHom (carrierEq B' s))).1
    change (a.hom.val s ≫ h'.val s) ≫ eqToHom (carrierEq B' s) =
      (h.val s ≫ (P.map b.hom).val s) ≫ eqToHom (carrierEq B' s)
    rw [Category.assoc, hH' s, Category.assoc, pull_map b.hom s,
      ← Category.assoc, hH s]
    exact square s
  · intro square s
    calc
      a.hom.val s ≫ H' s =
          (a.hom.val s ≫ h'.val s) ≫ eqToHom (carrierEq B' s) := by
        rw [Category.assoc, hH' s]
      _ = (h.val s ≫ (P.map b.hom).val s) ≫ eqToHom (carrierEq B' s) :=
        congrArg (fun f : A ⟶ P.obj B' => f.val s ≫ eqToHom (carrierEq B' s)) square
      _ = H s ≫ b.hom.val (σ s) := by
        rw [Category.assoc, pull_map b.hom s, ← Category.assoc, hH s]

/-- Theorem 7.6: every pair of endpoint isomorphisms satisfying the raw
carrier equation corresponds to exactly one actual core-comma morphism.
The inverse semantic square is constructed by mathlib's `Comma.isoMk`. -/
def rawSquareEquiv
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
    (pull_map : PullbackCarrierMapLaw r₀ r₁ P σ carrierEq)
    {A A' : r₀.Category} {B B' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'}
    {H : RawCarrierFamily r₀ r₁ σ A B} {H' : RawCarrierFamily r₀ r₁ σ A' B'}
    (hH : RepresentsRawFamily carrierEq h H)
    (hH' : RepresentsRawFamily carrierEq h' H') :
    {p : (A ≅ A') × (B ≅ B') // RawSquare H H' p.1 p.2} ≃
      ActualCoreCommaHom h h' where
  toFun p := ⟨Comma.isoMk p.val.1 p.val.2
    ((rawSquare_iff_semanticSquare carrierEq pull_map hH hH' p.val.1 p.val.2).mp p.property)⟩
  invFun f := ⟨(Comma.leftIso f.iso, Comma.rightIso f.iso),
    (rawSquare_iff_semanticSquare carrierEq pull_map hH hH' _ _).mpr f.iso.hom.w⟩
  left_inv _ := by
    apply Subtype.ext
    apply Prod.ext <;> apply Iso.ext <;> rfl
  right_inv _ := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> rfl

/-- Constructor projection API: raw left isomorphisms are the actual source
components of the resulting semantic comparison. -/
@[simp] theorem rawSquareEquiv_left
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
    (pull_map : PullbackCarrierMapLaw r₀ r₁ P σ carrierEq)
    {A A' : r₀.Category} {B B' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'}
    {H : RawCarrierFamily r₀ r₁ σ A B} {H' : RawCarrierFamily r₀ r₁ σ A' B'}
    (hH : RepresentsRawFamily carrierEq h H)
    (hH' : RepresentsRawFamily carrierEq h' H')
    (p : {p : (A ≅ A') × (B ≅ B') // RawSquare H H' p.1 p.2}) :
    ((rawSquareEquiv carrierEq pull_map hH hH' p).iso.hom).left = p.val.1.hom := rfl

/-- Constructor projection API: raw right isomorphisms are the actual target
components of the resulting semantic comparison. -/
@[simp] theorem rawSquareEquiv_right
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P σ)
    (pull_map : PullbackCarrierMapLaw r₀ r₁ P σ carrierEq)
    {A A' : r₀.Category} {B B' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'}
    {H : RawCarrierFamily r₀ r₁ σ A B} {H' : RawCarrierFamily r₀ r₁ σ A' B'}
    (hH : RepresentsRawFamily carrierEq h H)
    (hH' : RepresentsRawFamily carrierEq h' H')
    (p : {p : (A ≅ A') × (B ≅ B') // RawSquare H H' p.1 p.2}) :
    ((rawSquareEquiv carrierEq pull_map hH hH' p).iso.hom).right = p.val.2.hom := rfl

/-- Identity endpoint isomorphisms satisfy the independent raw equation. -/
theorem rawSquare_id {A : r₀.Category} {B : r₁.Category}
    (H : RawCarrierFamily r₀ r₁ σ A B) : RawSquare H H (Iso.refl A) (Iso.refl B) := by
  intro s
  change 𝟙 _ ≫ H s = H s ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Successive raw squares compose by the actual endpoint isomorphisms. -/
theorem rawSquare_comp
    {A A' A'' : r₀.Category} {B B' B'' : r₁.Category}
    {H : RawCarrierFamily r₀ r₁ σ A B} {H' : RawCarrierFamily r₀ r₁ σ A' B'}
    {H'' : RawCarrierFamily r₀ r₁ σ A'' B''}
    {a : A ≅ A'} {b : B ≅ B'} {a' : A' ≅ A''} {b' : B' ≅ B''}
    (square : RawSquare H H' a b) (square' : RawSquare H' H'' a' b') :
    RawSquare H H'' (a ≪≫ a') (b ≪≫ b') := by
  intro s
  change (a.hom.val s ≫ a'.hom.val s) ≫ H'' s =
    H s ≫ (b.hom.val (σ s) ≫ b'.hom.val (σ s))
  rw [Category.assoc, square' s, ← Category.assoc, square s, Category.assoc]

/-- The sort component of an actual endpoint isomorphism is an isomorphism
in the ambient carrier category, with the specified forward and inverse maps. -/
@[simps] def carrierIso {A A' : r₀.Category} (a : A ≅ A') (s : S.SortType) :
    r₀.carrier A s ≅ r₀.carrier A' s where
  hom := a.hom.val s
  inv := a.inv.val s
  hom_inv_id := congrArg (fun f : A ⟶ A => f.val s) a.hom_inv_id
  inv_hom_id := congrArg (fun f : A' ⟶ A' => f.val s) a.inv_hom_id

/-- Inverting both actual endpoint isomorphisms reverses a raw square. -/
theorem rawSquare_inv
    {A A' : r₀.Category} {B B' : r₁.Category}
    {H : RawCarrierFamily r₀ r₁ σ A B} {H' : RawCarrierFamily r₀ r₁ σ A' B'}
    {a : A ≅ A'} {b : B ≅ B'} (square : RawSquare H H' a b) :
    RawSquare H' H a.symm b.symm := by
  intro s
  change a.inv.val s ≫ H s = H' s ≫ b.inv.val (σ s)
  have ha := (carrierIso a s).inv_hom_id
  have hb := (carrierIso b (σ s)).hom_inv_id
  change a.inv.val s ≫ a.hom.val s = 𝟙 _ at ha
  change b.hom.val (σ s) ≫ b.inv.val (σ s) = 𝟙 _ at hb
  calc
    a.inv.val s ≫ H s = a.inv.val s ≫ H s ≫
        (b.hom.val (σ s) ≫ b.inv.val (σ s)) := by rw [hb, Category.comp_id]
    _ = a.inv.val s ≫ (a.hom.val s ≫ H' s) ≫ b.inv.val (σ s) := by
      rw [← Category.assoc (H s), ← square s]
    _ = ((a.inv.val s ≫ a.hom.val s) ≫ H' s) ≫ b.inv.val (σ s) := by
      simp only [Category.assoc]
    _ = H' s ≫ b.inv.val (σ s) := by
      rw [ha, Category.id_comp]

/-- The source projection of the identity actual comparison is identity. -/
@[simp] theorem actualCoreCommaHom_id_left
    {A : r₀.Category} {B : r₁.Category} (h : A ⟶ P.obj B) :
    (show ActualCoreCommaHom h h from 𝟙 _).iso.hom.left = 𝟙 A := rfl

/-- The target projection of the identity actual comparison is identity. -/
@[simp] theorem actualCoreCommaHom_id_right
    {A : r₀.Category} {B : r₁.Category} (h : A ⟶ P.obj B) :
    (show ActualCoreCommaHom h h from 𝟙 _).iso.hom.right = 𝟙 B := rfl

/-- Source projections of actual comparison composition compose in order. -/
@[simp] theorem actualCoreCommaHom_comp_left
    {A A' A'' : r₀.Category} {B B' B'' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'} {h'' : A'' ⟶ P.obj B''}
    (f : ActualCoreCommaHom h h') (g : ActualCoreCommaHom h' h'') :
    (f ≫ g).iso.hom.left = f.iso.hom.left ≫ g.iso.hom.left := rfl

/-- Target projections of actual comparison composition compose in order. -/
@[simp] theorem actualCoreCommaHom_comp_right
    {A A' A'' : r₀.Category} {B B' B'' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'} {h'' : A'' ⟶ P.obj B''}
    (f : ActualCoreCommaHom h h') (g : ActualCoreCommaHom h' h'') :
    (f ≫ g).iso.hom.right = f.iso.hom.right ≫ g.iso.hom.right := rfl

/-- The source projection of an inverse actual comparison is the actual
inverse endpoint map, without a new choice of coordinates. -/
@[simp] theorem actualCoreCommaHom_inv_left
    {A A' : r₀.Category} {B B' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'} (f : ActualCoreCommaHom h h') :
    (Groupoid.inv f).iso.hom.left = (Comma.leftIso f.iso).inv := rfl

/-- The target projection of an inverse actual comparison is the actual
inverse endpoint map, without a new choice of coordinates. -/
@[simp] theorem actualCoreCommaHom_inv_right
    {A A' : r₀.Category} {B B' : r₁.Category}
    {h : A ⟶ P.obj B} {h' : A' ⟶ P.obj B'} (f : ActualCoreCommaHom h h') :
    (Groupoid.inv f).iso.hom.right = (Comma.rightIso f.iso).inv := rfl

end SHIGURE.SemanticChanges.PrimitiveComparisonSquares
