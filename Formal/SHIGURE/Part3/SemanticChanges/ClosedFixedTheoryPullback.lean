import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheories

/-! # Actual fixed-model pullback along every fixed-theory arrow

The complete fixed reduct is generated from the quotient under triangle and
actual model pullback composition. No fixed-preservation certificate is added.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheory

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K} (D : Structure K)

/-- The quotient fixed triangle generates the entire prescribed reduct. -/
theorem pullback_fixed (f : Hom P Q) (A : Q.fixedModels D) :
    P.names.val.restrict ((Theory.modelPullback f.theoryHom).obj A.model).obj = D := by
  calc
    _ = ((Theory.modelPullback P.names.val.ambientHom).obj
        ((Theory.modelPullback f.theoryHom).obj A.model)).obj :=
      (P.names.val.ambientHom_pullback_obj_restrict _).symm
    _ = ((Theory.modelPullback (P.names.val.ambientHom ≫ f.theoryHom)).obj A.model).obj := by
      rw [Theory.modelPullback_comp]
      rfl
    _ = Q.names.val.restrict A.model.obj := by
      rw [Hom.triangle, SignatureNames.ambientHom_pullback_obj_restrict]
    _ = D := A.fixed

/-- The actual original model pullback, equipped with its generated whole reduct equality. -/
def pullbackObj (f : Hom P Q) (A : Q.fixedModels D) : P.fixedModels D :=
  ⟨(Theory.modelPullback f.theoryHom).obj A.model, pullback_fixed D f A⟩

/-- Forgetting fixed data returns precisely the original quotient model pullback. -/
theorem pullbackObj_model (f : Hom P Q) (A : Q.fixedModels D) :
    (pullbackObj D f A).model = (Theory.modelPullback f.theoryHom).obj A.model := rfl

/-- Every carrier is the original carrier at the quotient sort map. -/
theorem pullbackObj_carrier (f : Hom P Q) (A : Q.fixedModels D)
    (s : P.theory.signature.SortType) :
    (pullbackObj D f A).model.obj.carrier s =
      A.model.obj.carrier (Theory.sortMap f.theoryHom s) :=
  Theory.modelPullback_carrier f.theoryHom A.model s

/-- A model-map component commutes with the equality transport of its sort. -/
private theorem onSort_cast {T : Theory.{u}} {A B : Model T} (g : A ⟶ B)
    {s t : T.signature.SortType} (h : s = t) (x : A.obj.carrier s) :
    cast (congrArg B.obj.carrier h) (g.hom.onSort s x) =
      g.hom.onSort t (cast (congrArg A.obj.carrier h) x) := by
  cases h
  rfl

/-- Pulling back any original fixed-model arrow generates the fixed-carrier condition. -/
theorem pullbackMap_fixes (f : Hom P Q) {A B : Q.fixedModels D}
    (g : FixedModel.Hom A B) :
    FixedModel.FixesCarriers (pullbackObj D f A) (pullbackObj D f B)
      ((Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom g)) := by
  intro s x
  have hs := Hom.sortMap_fixed f s
  have ea := pullbackObj_carrier D f A (P.names.val.onSort s)
  have eb := pullbackObj_carrier D f B (P.names.val.onSort s)
  have qa := congrArg A.model.obj.carrier hs
  have qb := congrArg B.model.obj.carrier hs
  have da := A.carrier_eq s
  have db := B.carrier_eq s
  apply (Equiv.cast ((pullbackObj D f B).carrier_eq s)).injective
  simp only [Equiv.cast_apply, cast_cast]
  change cast (eb.trans (qb.trans db))
      (((Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom g)).hom.onSort (P.names.val.onSort s) x) =
    cast (ea.trans (qa.trans da)) x
  calc
    _ = cast db (cast qb (cast eb
        (((Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom g)).hom.onSort (P.names.val.onSort s) x))) := by
      simp only [cast_cast]
    _ = cast db (cast qb ((FixedModel.Hom.modelHom g).hom.onSort _ (cast ea x))) := by
      rw [Theory.modelPullback_map_apply]
    _ = cast db ((FixedModel.Hom.modelHom g).hom.onSort (Q.names.val.onSort s) (cast qa (cast ea x))) := by
      rw [onSort_cast (FixedModel.Hom.modelHom g) hs]
    _ = cast db (cast (da.trans db.symm) (cast qa (cast ea x))) := by
      rw [g.fixes s]
    _ = _ := by simp only [cast_cast]

/-- The pullback of every original fixed-model arrow, with generated fixed components. -/
def pullbackMap (f : Hom P Q) {A B : Q.fixedModels D} (g : FixedModel.Hom A B) :
    FixedModel.Hom (pullbackObj D f A) (pullbackObj D f B) :=
  FixedModel.Hom.mk ((Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom g))
    (pullbackMap_fixes D f g)

/-- Forgetting a pulled-back arrow recovers the complete original model-map pullback. -/
theorem pullbackMap_modelHom (f : Hom P Q) {A B : Q.fixedModels D} (g : FixedModel.Hom A B) :
    (pullbackMap D f g).modelHom = (Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom g) := rfl

/-- Actual fixed-model pullback acts on all objects and all original model arrows. -/
def pullback (f : Hom P Q) : Q.fixedModels D ⥤ P.fixedModels D where
  obj A := pullbackObj D f A
  map g := pullbackMap D f g
  map_id A := by
    apply FixedModel.Hom.ext
    change (Theory.modelPullback f.theoryHom).map (𝟙 A.model) = 𝟙 _
    exact (Theory.modelPullback f.theoryHom).map_id A.model
  map_comp g h := by
    apply FixedModel.Hom.ext
    change (Theory.modelPullback f.theoryHom).map ((FixedModel.Hom.modelHom g) ≫ (FixedModel.Hom.modelHom h)) =
      (Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom g) ≫
        (Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom h)
    exact (Theory.modelPullback f.theoryHom).map_comp (FixedModel.Hom.modelHom g) (FixedModel.Hom.modelHom h)

/-- Object readout of the functor retains the independent original model pullback. -/
theorem pullback_obj_model (f : Hom P Q) (A : Q.fixedModels D) :
    ((pullback D f).obj A).model = (Theory.modelPullback f.theoryHom).obj A.model := rfl

/-- The functor generates the full prescribed reduct on every original object. -/
theorem pullback_obj_reduct (f : Hom P Q) (A : Q.fixedModels D) :
    P.names.val.restrict ((pullback D f).obj A).model.obj = D :=
  pullback_fixed D f A

/-- The functor's arrows retain the whole original model-map pullback. -/
theorem pullback_map_modelHom (f : Hom P Q) {A B : Q.fixedModels D} (g : FixedModel.Hom A B) :
    FixedModel.Hom.modelHom ((pullback D f).map g) =
      (Theory.modelPullback f.theoryHom).map (FixedModel.Hom.modelHom g) := rfl

/-- Every pulled-back arrow component reads the original component with both carrier casts. -/
theorem pullback_map_apply (f : Hom P Q) {A B : Q.fixedModels D} (g : FixedModel.Hom A B)
    (s : P.theory.signature.SortType) (x : ((pullback D f).obj A).model.obj.carrier s) :
    cast (pullbackObj_carrier D f B s)
        ((FixedModel.Hom.modelHom ((pullback D f).map g)).hom.onSort s x) =
      (FixedModel.Hom.modelHom g).hom.onSort (Theory.sortMap f.theoryHom s)
        (cast (pullbackObj_carrier D f A s) x) :=
  Theory.modelPullback_map_apply f.theoryHom (FixedModel.Hom.modelHom g) s x

/-- Forgetting after fixed-model pullback is the literal original model functor. -/
theorem pullback_forget (f : Hom P Q) :
    pullback D f ⋙ FixedModel.forget = FixedModel.forget ⋙ Theory.modelPullback f.theoryHom := rfl

end SHIGURE.SemanticChanges.ClosedFixedTheory
