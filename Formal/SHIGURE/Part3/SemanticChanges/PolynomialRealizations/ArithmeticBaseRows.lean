import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex

/-! # Coefficient reindexing for Proposition 7.9(4)

## Implementation notes

Precomposing each coefficient pseudofunctor keeps the actual theory pullbacks
from Setting 7.1. Its unit and compositor include transports along the functor
laws. Keeping these transports allows the original comparison cells to be
nontrivial, as happens for locally free models.
-/

open CategoryTheory CategoryTheory.Bicategory

universe au av bu bv iu iv cu cv

noncomputable section
namespace SHIGURE.SemanticChanges.TheoryRows

variable {A : Type au} {B : Type bu} {I : Type iu}
variable [Category.{av} A] [Category.{bv} B] [Category.{iv} I]
variable (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I) (F : A ⥤ B)

/-- Precompose the coefficient axis of the rows in Setting 7.1 along any functor. -/
def baseRows : TheoryRows.{au,av,iu,iv,cu,cv} A I where
  coeff X := F.toPseudoFunctor.comp (D.coeff X)
  pull R := D.pull (F.obj R)
  pull_id R := D.pull_id (F.obj R)
  pull_comp R := D.pull_comp (F.obj R)
  square f := D.square (F.map f)

/-- Reduce pullbacks in `baseRows` to the original pullbacks at image coefficients. -/
@[simp] theorem baseRows_pull (R : A) {X Y : I} (i : X ⟶ Y) :
    (D.baseRows F).pull R i = D.pull (F.obj R) i := rfl

/-- Reduce each coefficient change in `baseRows` to the original change at the image arrow. -/
@[simp] theorem baseRows_map (X : I) {R S : A} (f : R ⟶ S) :
    ((D.baseRows F).coeff X).map f.toLoc = (D.coeff X).map (F.map f).toLoc := rfl

/-- Prepending the transports from a functor law preserves a modification square.
Both vertical sides may carry arbitrary original comparison cells. -/
private theorem transport_square {C E H K : Cat.{cv,cu}} {p : C ⟶ E} {q : H ⟶ K}
    {l₀ l l' : C ⟶ H} {r₀ r r' : E ⟶ K} {a : l ⟶ l'} {b : r ⟶ r'}
    {e : p ≫ r = l ≫ q} {e' : p ≫ r' = l' ≫ q}
    {hl : l₀ = l} {hr : r₀ = r} {e₀ : p ≫ r₀ = l₀ ≫ q}
    (h : p ◁ b ≫ eqToHom e' = eqToHom e ≫ a ▷ q) :
    p ◁ (eqToHom hr ≫ b) ≫ eqToHom e' = eqToHom e₀ ≫ (eqToHom hl ≫ a) ▷ q := by
  subst l₀
  subst r₀
  simpa only [eqToHom_refl, Category.id_comp] using h

/-- The unit square for `baseRows` follows from the original square at the image object. -/
theorem baseRows_unitNatural (unit : ∀ R, D.UnitNatural R) (R : A) :
    (D.baseRows F).UnitNatural R := by
  intro X Y i
  simp only [UnitAt, baseRows, Pseudofunctor.comp_mapId, Functor.toPseudoFunctor_mapId,
    PrelaxFunctor.map₂Iso_eqToIso, Iso.trans_hom, eqToIso.hom]
  exact transport_square (unit (F.obj R) i)

/-- The compositor square for `baseRows` uses the original square at the two image arrows. -/
theorem baseRows_compNatural
    (comp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T), D.CompNatural f g)
    {R S T : A} (f : R ⟶ S) (g : S ⟶ T) :
    (D.baseRows F).CompNatural f g := by
  intro X Y i
  simp only [CompAt, baseRows, Pseudofunctor.comp_mapComp, Functor.toPseudoFunctor_mapComp,
    PrelaxFunctor.map₂Iso_eqToIso, Iso.trans_hom, eqToIso.hom]
  exact transport_square (comp (F.map f) (F.map g) i)

end SHIGURE.SemanticChanges.TheoryRows
