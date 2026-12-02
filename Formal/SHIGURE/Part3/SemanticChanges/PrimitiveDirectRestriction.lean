import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonSquares
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Direct restriction of comparison symbols

Construction 7.5 retains a component of a comparison family by applying the
inclusion of sorts to its index. Both endpoints may change coordinates along
the specified carrier identifications. Setting 7.1 determines these
identifications on morphisms as well as objects.

## Implementation notes

The comma category used here has carrier families as its middle category.
Its structure map is the written family itself. This gives an action on
all written families before imposing any primitive equations. The semantic
comma category instead has models as its middle category. The theorem
`represents_restrict` connects the two constructions on arbitrary state
maps. Arbitrary endpoint categories allow the carrier functors to factor
through a forgetful functor from models with fixed references.
-/

open CategoryTheory

universe u v w t h d

namespace SHIGURE.SemanticChanges.PrimitiveDirectRestriction

/-- All carriers and the actual components of every preserving model map. -/
def ruleCarriers {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
    (r : StructureRule.{u,v,w,t,h,d} S C O) : r.Category ⥤ (S.SortType → C) where
  obj A := r.carrier A
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C : Type*} [Category* C] {I J K : Type*}
variable {E F E' F' E'' F'' : Type*}
variable [Category* E] [Category* F] [Category* E'] [Category* F']
variable [Category* E''] [Category* F'']

/-- Pull back a carrier family along the actual sort function. -/
abbrev select (C : Type*) [Category* C] (e : J → I) : (I → C) ⥤ (J → C) :=
  Pi.comap (fun _ : I => C) e

/-- The model-level carrier computation of a declaration restriction. In
particular, this is checked on noninvertible model maps. -/
structure Retains (X : E ⥤ (I → C)) (U : E' ⥤ (J → C))
    (L : E ⥤ E') (e : J → I) : Prop where
  /-- Retaining a named sort retains its carrier. -/
  carrier (A : E) (s : J) : U.obj (L.obj A) s = X.obj A (e s)
  /-- Retaining a morphism retains the same named component. -/
  map_carrier {A B : E} (f : A ⟶ B) (s : J) :
    U.map (L.map f) s ≫ eqToHom (carrier B s) =
      eqToHom (carrier A s) ≫ X.map f (e s)

variable {X : E ⥤ (I → C)} {Y : F ⥤ (I → C)}
variable {U : E' ⥤ (J → C)} {V : F' ⥤ (J → C)}
variable {L : E ⥤ E'} {R : F ⥤ F'} {e : J → I}

/-- The named carrier identifications are natural on the actual restriction
functor. Their components are precisely the specified equality transports. -/
def Retains.coordinates (q : Retains X U L e) : L ⋙ U ≅ X ⋙ select C e :=
  NatIso.pi' fun s => NatIso.ofComponents
    (fun A => eqToIso (q.carrier A s)) (fun f => q.map_carrier f s)

/-- Actual `StructureRule` endpoint restrictions supply the general
carrier-functor law directly, including its action on noninvertible maps. -/
def ofRuleRestriction {S T : Signature.{u}} {A : Cat.{v,w}} {O N : Type*}
    {r : StructureRule S A O} {p : StructureRule T A N}
    {P : p.Category ⥤ r.Category} {n : S.SortType → T.SortType}
    (c : PullbackCarrierIdentification r p P n)
    (maps : PrimitiveComparisonSquares.PullbackCarrierMapLaw r p P n c) :
    Retains (ruleCarriers p) (ruleCarriers r) P n := ⟨c, maps⟩

/-- Reindex both target carrier diagrams by their actual interpretation sort
functions. The commuting sort square supplies the sole extra transport. -/
def Retains.translated {T T' : Type*} {Y : F ⥤ (T → C)} {V : F' ⥤ (T' → C)}
    {n : T' → T} (q : Retains Y V R n) (σ : I → T) (τ : J → T')
    (square : ∀ s, n (τ s) = σ (e s)) :
    Retains (Y ⋙ select C σ) (V ⋙ select C τ) R e where
  carrier B s := (q.carrier B (τ s)).trans (congrArg (Y.obj B) (square s))
  map_carrier {A B} f s := by
    have reindex {i j : T} (hij : i = j) :
        Y.map f i ≫ eqToHom (congrArg (Y.obj B) hij) =
          eqToHom (congrArg (Y.obj A) hij) ≫ Y.map f j := by
      cases hij
      simp
    change V.map (R.map f) (τ s) ≫ eqToHom _ = eqToHom _ ≫ Y.map f (σ (e s))
    rw [← eqToHom_trans (q.carrier B (τ s)) (congrArg (Y.obj B) (square s)),
      ← eqToHom_trans (q.carrier A (τ s)) (congrArg (Y.obj A) (square s)),
      ← Category.assoc, q.map_carrier, Category.assoc, reindex (square s), Category.assoc]

/-- The direct raw object and comparison action of Construction 7.5. The
middle functor is literal projection on every independently supplied family. -/
def restrictRaw (q : Retains X U L e) (p : Retains Y V R e) : Comma X Y ⥤ Comma U V :=
  Comma.map q.coordinates.hom p.coordinates.inv

/-- The object computation reads the original symbol at the retained
sort, with the two necessary changes of endpoint coordinates. -/
theorem restrictRaw_component (q : Retains X U L e) (p : Retains Y V R e)
    (H : Comma X Y) (s : J) :
    ((restrictRaw q p).obj H).hom s =
      eqToHom (q.carrier H.left s) ≫ H.hom (e s) ≫ eqToHom (p.carrier H.right s).symm := rfl

/-- Direct restriction takes the two endpoint comparisons to their actual
images. Both isomorphisms may be nonidentity. -/
theorem restrictRaw_comparison (q : Retains X U L e) (p : Retains Y V R e)
    {H H' : Core (Comma X Y)} (f : H ⟶ H') :
    (((restrictRaw q p).core.map f).iso.hom.left = L.map f.iso.hom.left) ∧
      (((restrictRaw q p).core.map f).iso.hom.right = R.map f.iso.hom.right) :=
  ⟨rfl, rfl⟩

/-- Every retained square commutes on the selected components of the
original family, for arbitrary endpoint maps. -/
theorem restrictRaw_square (q : Retains X U L e) (p : Retains Y V R e)
    {H H' : Comma X Y} (f : H ⟶ H') (s : J) :
    U.map (L.map f.left) s ≫ ((restrictRaw q p).obj H').hom s =
      ((restrictRaw q p).obj H).hom s ≫ V.map (R.map f.right) s :=
  congrFun ((restrictRaw q p).map f).w s

/-- Carrier identifications for an actual theory pullback are natural by
the specified action of the pullback on morphisms. -/
def pullCoordinates {S T : Signature.{u}} {A : Cat.{v,w}} {O N : Type*}
    {r : StructureRule S A O} {p : StructureRule T A N}
    {P : p.Category ⥤ r.Category} {n : S.SortType → T.SortType}
    (c : PullbackCarrierIdentification r p P n)
    (maps : PrimitiveComparisonSquares.PullbackCarrierMapLaw r p P n c) :
    P ⋙ ruleCarriers r ≅ ruleCarriers p ⋙ select A n :=
  (ofRuleRestriction c maps).coordinates

/-- Setting 7.1 identifies the two carrier readings of the model-level
restriction/pullback comparison. Its arguments are independent of raw symbols. -/
def Compatible {P : F ⥤ E} {P' : F' ⥤ E'}
    (q : Retains X U L e) (p : Retains Y V R e)
    (v : P ⋙ X ≅ Y) (u : P' ⋙ U ≅ V) (χ : P ⋙ L ≅ R ⋙ P') : Prop :=
  ∀ B, U.map (χ.hom.app B) ≫ u.hom.app (R.obj B) =
    q.coordinates.hom.app (P.obj B) ≫ (select C e).map (v.hom.app B) ≫
      p.coordinates.inv.app B

/-- The direct raw restriction represents the restricted semantic map.
Only the model-level carrier computation of the comparison and the
actual restriction on endpoint morphisms enter the proof. -/
theorem represents_restrict {P : F ⥤ E} {P' : F' ⥤ E'}
    (q : Retains X U L e) (p : Retains Y V R e)
    (v : P ⋙ X ≅ Y) (u : P' ⋙ U ≅ V) (χ : P ⋙ L ≅ R ⋙ P')
    (coh : Compatible q p v u χ) (H : Comma X Y) (g : H.left ⟶ P.obj H.right)
    (represents : X.map g ≫ v.hom.app H.right = H.hom) :
    U.map (L.map g ≫ χ.hom.app H.right) ≫ u.hom.app (R.obj H.right) =
      ((restrictRaw q p).obj H).hom := by
  change _ = q.coordinates.hom.app H.left ≫ (select C e).map H.hom ≫
    p.coordinates.inv.app H.right
  have natural := q.coordinates.hom.naturality g
  change U.map (L.map g) ≫ q.coordinates.hom.app (P.obj H.right) =
    q.coordinates.hom.app H.left ≫ (select C e).map (X.map g) at natural
  rw [U.map_comp, Category.assoc, coh H.right, ← Category.assoc, natural]
  simp only [Category.assoc, ← represents, Functor.map_comp]

/-- Identity declaration restriction has its literal sort computation. -/
def Retains.identity (X : E ⥤ (I → C)) : Retains X X (𝟭 E) id where
  carrier _ _ := rfl
  map_carrier _ _ := by simp

/-- Two declaration restrictions retain the composite sort index and
compose the actual endpoint functors. -/
def Retains.comp {W : E'' ⥤ (K → C)} {M : E' ⥤ E''} {j : K → J}
    (q : Retains X U L e) (t : Retains U W M j) :
    Retains X W (L ⋙ M) (e ∘ j) where
  carrier A s := (t.carrier (L.obj A) s).trans (q.carrier A (j s))
  map_carrier {A B} f s := by
    change W.map (M.map (L.map f)) s ≫ eqToHom _ = eqToHom _ ≫ X.map f (e (j s))
    rw [← eqToHom_trans (t.carrier (L.obj B) s) (q.carrier B (j s)),
      ← eqToHom_trans (t.carrier (L.obj A) s) (q.carrier A (j s)),
      ← Category.assoc, t.map_carrier, Category.assoc, q.map_carrier, Category.assoc]

/-- Identity restriction reads every symbol back exactly. -/
theorem restrictRaw_identity (H : Comma X Y) (s : I) :
    ((restrictRaw (Retains.identity X) (Retains.identity Y)).obj H).hom s = H.hom s := by
  rw [restrictRaw_component]
  simp

/-- The two readings of a twice-restricted symbol coincide, including
the transports between the three sets of endpoint coordinates. -/
theorem restrictRaw_comp {W : E'' ⥤ (K → C)} {Z : F'' ⥤ (K → C)}
    {M : E' ⥤ E''} {N : F' ⥤ F''} {j : K → J}
    (q : Retains X U L e) (p : Retains Y V R e)
    (t : Retains U W M j) (a : Retains V Z N j) (H : Comma X Y) (s : K) :
    ((restrictRaw t a).obj ((restrictRaw q p).obj H)).hom s =
      ((restrictRaw (q.comp t) (p.comp a)).obj H).hom s := by
  simp only [restrictRaw_component, Function.comp_apply,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end SHIGURE.SemanticChanges.PrimitiveDirectRestriction
