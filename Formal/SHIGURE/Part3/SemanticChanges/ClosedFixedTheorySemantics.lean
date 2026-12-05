import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryCoherence
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Contravariant semantics for arbitrary closed fixed vocabularies

Setting 7.1 is realized by the actual quotient theory category and the actual
fixed-model categories of Definition 2.2, for every prescribed structure.

## Implementation notes

The strict functor is promoted with mathlib's `Functor.toPseudoFunctor'`, the
construction also used by `setTheorySemantics`. Its unit and compositor are
identified with the previously proved cast-identity comparisons. All three
coherence laws are inherited from that construction.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheory

open CategoryTheory CategoryTheory.Bicategory

variable {K : Signature.{u}} (D : Structure K)

/-- Setting 7.1's strict contravariant action on the actual fixed-model categories. -/
def fixedModelSemantics : (ClosedFixedTheory K)ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj P := Cat.of (P.unop.fixedModels D)
  map f := (pullback D f.unop).toCatHom
  map_id P := by
    apply Cat.ext
    exact pullback_id D P.unop
  map_comp f g := by
    apply Cat.ext
    exact pullback_comp D g.unop f.unop

/-- The semantic object retains the prescribed entire fixed reduct. -/
theorem fixedModelSemantics_obj (P : ClosedFixedTheory K) :
    (fixedModelSemantics D).obj (Opposite.op P) = Cat.of (P.fixedModels D) := rfl

/-- Every quotient interpretation acts by its original fixed-model pullback functor. -/
theorem fixedModelSemantics_map {P Q : ClosedFixedTheory K} (f : Hom P Q) :
    ((fixedModelSemantics D).map f.op).toFunctor = pullback D f := rfl

/-- Setting 7.1's coherent weak action, obtained from the proved strict action. -/
def actualTheorySemantics :
    Pseudofunctor (LocallyDiscrete (ClosedFixedTheory K)ᵒᵖ) Cat.{u, u + 1} :=
  (fixedModelSemantics D).toPseudoFunctor'

/-- The weak action's objects are the original fixed-model categories. -/
theorem actualTheorySemantics_obj (P : ClosedFixedTheory K) :
    (actualTheorySemantics D).obj ⟨Opposite.op P⟩ = Cat.of (P.fixedModels D) := rfl

/-- The weak action's arrows remain the original functors on all models and model maps. -/
theorem actualTheorySemantics_map {P Q : ClosedFixedTheory K} (f : Hom P Q) :
    ((actualTheorySemantics D).map f.op.toLoc).toFunctor = pullback D f := rfl

/-- The pseudofunctor unit is the inverse of Setting 7.1's `η : Id ≅ id*`. -/
theorem actualTheorySemantics_unit (P : ClosedFixedTheory K) :
    Cat.Hom.toNatIso ((actualTheorySemantics D).mapId ⟨Opposite.op P⟩) =
      (eta D P).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  change ((actualTheorySemantics D).mapId ⟨Opposite.op P⟩).hom.toNatTrans.app A =
    (eta D P).inv.app A
  simp only [actualTheorySemantics, Functor.toPseudoFunctor'_mapId, eqToIso.hom,
    Cat.eqToHom_app, eta_inv_app]

/-- The pseudofunctor compositor is the inverse of Setting 7.1's `κ`. -/
theorem actualTheorySemantics_composition {P Q R : ClosedFixedTheory K}
    (f : Hom P Q) (g : Hom Q R) :
    Cat.Hom.toNatIso
        ((actualTheorySemantics D).mapComp g.op.toLoc f.op.toLoc) =
      (kappa D f g).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  change ((actualTheorySemantics D).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app A =
    (kappa D f g).inv.app A
  simp only [actualTheorySemantics, Functor.toPseudoFunctor'_mapComp, eqToIso.hom,
    Cat.eqToHom_app, kappa_inv_app]

/-- Setting 7.1's associativity pentagon is mathlib's actual pseudofunctor coherence.
The preceding comparison theorem identifies every compositor with `κ⁻¹`. -/
theorem actualTheorySemantics_associativity {P Q R S : ClosedFixedTheory K}
    (f : Hom P Q) (g : Hom Q R) (h : Hom R S) :
    let F := actualTheorySemantics D
    let a := h.op.toLoc
    let b := g.op.toLoc
    let c := f.op.toLoc
    F.map₂ (α_ a b c).hom =
      (F.mapComp (a ≫ b) c).hom ≫ (F.mapComp a b).hom ▷ F.map c ≫
        (α_ (F.map a) (F.map b) (F.map c)).hom ≫
        F.map a ◁ (F.mapComp b c).inv ≫ (F.mapComp a (b ≫ c)).inv :=
  (actualTheorySemantics D).map₂_associator h.op.toLoc g.op.toLoc f.op.toLoc

/-- Setting 7.1's left unit triangle follows from the constructed pseudofunctor.
Its unit and compositor have the explicit `η⁻¹` and `κ⁻¹` readouts above. -/
theorem actualTheorySemantics_left_unit {P Q : ClosedFixedTheory K} (f : Hom P Q) :
    let F := actualTheorySemantics D
    let a := f.op.toLoc
    F.map₂ (λ_ a).hom =
      (F.mapComp (𝟙 _) a).hom ≫ (F.mapId _).hom ▷ F.map a ≫ (λ_ (F.map a)).hom :=
  (actualTheorySemantics D).map₂_left_unitor f.op.toLoc

/-- Setting 7.1's right unit triangle follows from the same constructed pseudofunctor. -/
theorem actualTheorySemantics_right_unit {P Q : ClosedFixedTheory K} (f : Hom P Q) :
    let F := actualTheorySemantics D
    let a := f.op.toLoc
    F.map₂ (ρ_ a).hom =
      (F.mapComp a (𝟙 _)).hom ≫ F.map a ◁ (F.mapId _).hom ≫ (ρ_ (F.map a)).hom :=
  (actualTheorySemantics D).map₂_right_unitor f.op.toLoc

end SHIGURE.SemanticChanges.ClosedFixedTheory
