import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryComposition

/-! # Actual fixed Set composition on the original primitive carriers -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory LiteralMixed

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)
variable {A B C : TotalCategory (semantics I D)}

/-- A state arrow on its original target carrier, indexed by the quotient sort map. -/
def statePoint (f : A ⟶ B) (s : (I.obj A.base).theory.signature.SortType)
    (x : A.fiber.model.obj.carrier s) : B.fiber.model.obj.carrier (indexSort I f.base s) :=
  cast (ClosedFixedTheory.pullbackObj_carrier D (I.map f.base) B.fiber s)
    ((FixedModel.Hom.modelHom f.fiber).hom.onSort s x)

/-- Actual η acts by the identity on every original carrier. -/
theorem statePoint_id (A : TotalCategory (semantics I D))
    (s : (I.obj A.base).theory.signature.SortType) (x : A.fiber.model.obj.carrier s) :
    cast (congrArg A.fiber.model.obj.carrier (indexSort_id I A.base s))
      (statePoint I D (𝟙 A) s x) = x := by
  apply eq_of_heq
  simp only [statePoint, state_id, FixedModel.Hom.modelHom_comp, Model.comp_apply,
    ClosedFixedTheory.eqToHom_apply, ClosedFixedTheory.eta_hom_apply, cast_heq_iff_heq]
  rfl

/-- Use the given composite interpretation and the carrier action of kappa to compute the composite
state pointwise in Theorem 7.7. -/
private theorem fixedStatePoint_comp {P Q R : ClosedFixedTheory K}
    (u : P ⟶ Q) (v : Q ⟶ R) {uv : P ⟶ R} (same : u ≫ v = uv)
    {A : P.fixedModels D} {B : Q.fixedModels D} {C : R.fixedModels D}
    (f : FixedModel.Hom A ((ClosedFixedTheory.pullback D u).obj B))
    (g : FixedModel.Hom B ((ClosedFixedTheory.pullback D v).obj C))
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (ClosedFixedTheory.pullbackObj_carrier D uv C s)
      ((FixedModel.Hom.modelHom
        (f ≫ (ClosedFixedTheory.pullback D u).map g ≫ (ClosedFixedTheory.kappa D u v).hom.app C ≫
          eqToHom (congrArg (fun w => (ClosedFixedTheory.pullback D w).obj C) same))).hom.onSort s x) ≍
      cast (ClosedFixedTheory.pullbackObj_carrier D v C (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom u) s))
        ((FixedModel.Hom.modelHom g).hom.onSort (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom u) s)
          (cast (ClosedFixedTheory.pullbackObj_carrier D u B s)
            ((FixedModel.Hom.modelHom f).hom.onSort s x))) := by
  simp only [FixedModel.Hom.modelHom_comp, Model.comp_apply, ClosedFixedTheory.eqToHom_apply,
    ClosedFixedTheory.kappa_hom_apply, cast_heq_iff_heq]
  have h := ClosedFixedTheory.pullback_map_apply D u g s ((FixedModel.Hom.modelHom f).hom.onSort s x)
  exact (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _).symm)

/-- On carriers the actual κ contributes only transport. The second state
map is evaluated precisely at the sort translated by the first arrow. -/
theorem statePoint_comp (f : A ⟶ B) (g : B ⟶ C)
    (s : (I.obj A.base).theory.signature.SortType) (x : A.fiber.model.obj.carrier s) :
    cast (congrArg C.fiber.model.obj.carrier (indexSort_comp I f.base g.base s))
        (statePoint I D (f ≫ g) s x) =
      statePoint I D g (indexSort I f.base s) (statePoint I D f s x) := by
  apply eq_of_heq
  rw [cast_heq_iff_heq]
  unfold statePoint
  rw [state_comp]
  exact fixedStatePoint_comp D (I.map f.base) (I.map g.base) (I.map_comp f.base g.base).symm
    f.fiber g.fiber s x

/-- Theorem 7.6 reads the lawful raw variable family from the actual state arrow. -/
def readState (f : A ⟶ B) :
    LawfulVariableMaps (I.map f.base) D A.fiber B.fiber :=
  (fixedHomEquiv (I.map f.base) D A.fiber B.fiber).symm f.fiber

/-- Readback agrees with the actual state value on every original sort,
including the one prescribed identity on fixed sorts. -/
theorem readState_point (f : A ⟶ B) (s : (I.obj A.base).theory.signature.SortType)
    (x : A.fiber.model.obj.carrier s) :
    completeMaps (I.map f.base) D A.fiber B.fiber (readState I D f).val s x =
      statePoint I D f s x := by
  simpa only [statePoint, readState, Equiv.apply_symm_apply] using
    (fixedHomEquiv_apply (I.map f.base) D A.fiber B.fiber (readState I D f) s x).symm

/-- Reading an original raw arrow restores the entire lawful primitive family. -/
theorem readState_raw (X : RawChange I D) :
    readState I D (arrow I D X).hom = X.2.2.2.2.2 :=
  (fixedHomEquiv (I.map X.2.2.1) D X.2.2.2.1 X.2.2.2.2.1).symm_apply_apply _

/-- In the comparison presentation the raw composite has component
`H'_s = K_{u(s)} H_s`, with the canonical equality of quotient target sorts. -/
theorem readState_comp_point (f : A ⟶ B) (g : B ⟶ C)
    (s : (I.obj A.base).theory.signature.SortType) (x : A.fiber.model.obj.carrier s) :
    cast (congrArg C.fiber.model.obj.carrier (indexSort_comp I f.base g.base s))
      (completeMaps (I.map (f ≫ g).base) D A.fiber C.fiber
        (readState I D (f ≫ g)).val s x) =
      completeMaps (I.map g.base) D B.fiber C.fiber (readState I D g).val
        (indexSort I f.base s)
        (completeMaps (I.map f.base) D A.fiber B.fiber (readState I D f).val s x) := by
  simpa only [readState_point] using statePoint_comp I D f g s x

/-- The comparison presentation reads the actual identity carrier function. -/
theorem readState_id_point (A : TotalCategory (semantics I D))
    (s : (I.obj A.base).theory.signature.SortType) (x : A.fiber.model.obj.carrier s) :
    cast (congrArg A.fiber.model.obj.carrier (indexSort_id I A.base s))
      (completeMaps (I.map (𝟙 A : A ⟶ A).base) D A.fiber A.fiber (readState I D (𝟙 A)).val s x) = x := by
  simpa only [readState_point] using statePoint_id I D A s x

end SHIGURE.SemanticChanges.NativeSetFixedTheory
