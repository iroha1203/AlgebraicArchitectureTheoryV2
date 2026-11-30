import Formal.SHIGURE.Part2.Schemes.AlgebraOperations
import Formal.SHIGURE.Part2.Families.FppfLawReflection
import Formal.SHIGURE.Part2.Families.StructuredOperationDescent
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentAlgebraPseudofunctor
import Formal.SHIGURE.Part2.Schemes.AlgebraModuleAffinePullback
import Formal.SHIGURE.Part2.Schemes.StrongTransDescent

/-! # Effective fppf descent of actual quasi-coherent algebra sheaves

Ordinary local algebras under the actual structure sheaves, with their
overlap algebra comparisons, descend to a global quasi-coherent algebra.
The actual comparison is an equivalence on objects and every algebra
morphism, over an arbitrary fppf covering family of an arbitrary scheme.

## Implementation notes

The canonical algebra/module pullback comparison transfers the ordinary
datum to module descent. Full faithfulness descends unit and tensor
multiplication. The original module-pullback units detect sections on
every open, so the ring equations are reflected from the original local
algebras. Reconstruction returns an actual algebra sheaf. Its local
algebra-adjoint comparisons are isomorphisms and form the descent
counit. The same module comparison descends all algebra morphisms.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite Scheme.Modules
open scoped TensorProduct

noncomputable section

universe u v

variable {X : Scheme.{u}}

/-- Ordinary local quasi-coherent algebra descent data over the actual
fppf cover: local algebras and their overlap algebra comparisons. -/
abbrev FppfAlgebraDescentData (cover : FppfCover.{u,v} X) :=
  quasiCoherentSheafAlgebrasPseudofunctor.DescentData cover.f

/-- Restrict a global actual quasi-coherent algebra to its ordinary
local algebras and canonical overlap comparisons. -/
abbrev fppfAlgebraComparison (cover : FppfCover.{u,v} X) :=
  quasiCoherentSheafAlgebrasPseudofunctor.toDescentData cover.f

/-- The actual algebra carrier functor on quasi-coherent fibers.
It keeps every underlying module map; quasi-coherence is unchanged. -/
def quasiCoherentAlgebraUnderlyingFunctor (X : Scheme.{u}) :
    quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X)) ⥤
      quasiCoherentModulesPseudofunctor.obj (.mk (op X)) where
  obj C := ⟨algebraUnderlyingModule C.obj, C.property⟩
  map m := ObjectProperty.homMk ((algebraUnderlyingFunctor X).map m.hom)
  map_id C := ObjectProperty.hom_ext _ ((algebraUnderlyingFunctor X).map_id C.obj)
  map_comp m n := ObjectProperty.hom_ext _ ((algebraUnderlyingFunctor X).map_comp m.hom n.hom)

/-- The carrier functor is faithful on the actual full subcategories. -/
instance quasiCoherentAlgebraUnderlyingFunctor_faithful (X : Scheme.{u}) :
    (quasiCoherentAlgebraUnderlyingFunctor X).Faithful where
  map_injective := by
    intro C D m n eq
    apply ObjectProperty.hom_ext
    exact (algebraUnderlyingFunctor X).map_injective (congrArg (fun h => h.hom) eq)

/-- The canonical pullback comparison on quasi-coherent fibers, retaining
the actual module map fixed by the original algebra-adjunction unit. -/
def quasiCoherentAlgebraUnderlyingPullbackMap {Y : Scheme.{u}} (f : Y ⟶ X) :
    quasiCoherentAlgebraUnderlyingFunctor X ⋙
        (quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor ⟶
      (quasiCoherentSheafAlgebrasPseudofunctor.map f.op.toLoc).toFunctor ⋙
        quasiCoherentAlgebraUnderlyingFunctor Y where
  app C := ObjectProperty.homMk (pullbackAlgebraUnderlyingMap f C.obj)
  naturality := by
    intro C D m
    exact ObjectProperty.hom_ext _ (pullbackAlgebraUnderlyingMap_naturality f m.hom)

/-- The canonical carrier pullback comparison is an isomorphism for
the actual quasi-coherent algebra fibers, with its original forward map. -/
def quasiCoherentAlgebraUnderlyingPullbackIso {Y : Scheme.{u}} (f : Y ⟶ X) :
    quasiCoherentAlgebraUnderlyingFunctor X ⋙
        (quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor ≅
      (quasiCoherentSheafAlgebrasPseudofunctor.map f.op.toLoc).toFunctor ⋙
        quasiCoherentAlgebraUnderlyingFunctor Y :=
  NatIso.ofComponents (fun C => ObjectProperty.isoMk _
    (pullbackAlgebraUnderlyingModuleIso f C.obj C.property))
    (by intro C D m; exact ObjectProperty.hom_ext _ (pullbackAlgebraUnderlyingMap_naturality f m.hom))

/-- A commuting square with invertible vertical sides gives the corresponding square for their
 inverses. -/
private theorem inverse_comparison_square {C : Type*} [Category* C]
    {A B C' D : C} (a : A ≅ B) (d : C' ≅ D) (b : A ⟶ C') (c : B ⟶ D)
    (eq : a.hom ≫ c = b ≫ d.hom) : a.inv ≫ b = c ≫ d.inv := by
  apply (cancel_epi a.hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, eq, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The inverses of the algebra-to-module pullback comparisons respect composition of the actual
 scheme pullbacks. -/
private theorem algebraCarrierInverseComp {Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (C : Under X.sheaf) (qc : IsQuasiCoherentSheafAlgebra C) :
    (pullbackAlgebraUnderlyingModuleIso (g ≫ f) C qc).inv ≫
        (Scheme.Modules.pullbackComp g f).inv.app (algebraUnderlyingModule C) =
      (algebraUnderlyingFunctor Z).map ((pullbackAlgebraComp f g).inv.app C) ≫
        (pullbackAlgebraUnderlyingModuleIso g ((pullbackAlgebra f).obj C) (qc.pullback f)).inv ≫
        (Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingModuleIso f C qc).inv := by
  let a := pullbackAlgebraUnderlyingModuleIso (g ≫ f) C qc
  let d := (Scheme.Modules.pullback g).mapIso (pullbackAlgebraUnderlyingModuleIso f C qc) ≪≫
    pullbackAlgebraUnderlyingModuleIso g ((pullbackAlgebra f).obj C) (qc.pullback f)
  exact inverse_comparison_square a d
    ((Scheme.Modules.pullbackComp g f).inv.app (algebraUnderlyingModule C))
    ((algebraUnderlyingFunctor Z).map ((pullbackAlgebraComp f g).inv.app C))
    (pullbackAlgebraUnderlyingMap_comp_inv f g C)

/-- The carrier component forgets algebra operations and retains the underlying quasi-coherent
 module maps. -/
private def algebraCarrierApp (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    quasiCoherentSheafAlgebrasPseudofunctor.obj X ⟶ quasiCoherentModulesPseudofunctor.obj X :=
  (quasiCoherentAlgebraUnderlyingFunctor X.as.unop).toCatHom

/-- The inverse canonical carrier comparison intertwines algebra pullback followed by forgetting
 with module pullback. -/
private def algebraCarrierNaturality {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    quasiCoherentSheafAlgebrasPseudofunctor.map f ≫ algebraCarrierApp Y ≅
      algebraCarrierApp X ≫ quasiCoherentModulesPseudofunctor.map f :=
  Cat.Hom.isoMk (quasiCoherentAlgebraUnderlyingPullbackIso f.as.unop).symm

/-- The carrier comparison respects the algebra and module identity-pullback constraints. -/
private theorem algebraCarrier_naturality_id (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (algebraCarrierNaturality (𝟙 X)).hom ≫
      algebraCarrierApp X ◁ (quasiCoherentModulesPseudofunctor.mapId X).hom =
    (quasiCoherentSheafAlgebrasPseudofunctor.mapId X).hom ▷ algebraCarrierApp X ≫
      (λ_ (algebraCarrierApp X)).hom ≫ (ρ_ (algebraCarrierApp X)).inv := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext C
  apply ObjectProperty.hom_ext
  let k := pullbackAlgebraUnderlyingModuleIso (𝟙 X.as.unop) C.obj C.property
  change k.inv ≫ (Scheme.Modules.pullbackId X.as.unop).hom.app (algebraUnderlyingModule C.obj) =
    (algebraUnderlyingFunctor X.as.unop).map ((pullbackAlgebraId X.as.unop).hom.app C.obj) ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.comp_id]
  apply (cancel_epi k.hom).1
  rw [Iso.hom_inv_id_assoc]
  exact (pullbackAlgebraUnderlyingMap_id X.as.unop C.obj).symm

/-- The carrier comparison respects the composition constraints of algebra and module pullback. -/
private theorem algebraCarrier_naturality_comp {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (algebraCarrierNaturality (f ≫ g)).hom ≫
      algebraCarrierApp X ◁ (quasiCoherentModulesPseudofunctor.mapComp f g).hom =
    (quasiCoherentSheafAlgebrasPseudofunctor.mapComp f g).hom ▷ algebraCarrierApp Z ≫
      (α_ _ _ _).hom ≫ quasiCoherentSheafAlgebrasPseudofunctor.map f ◁
      (algebraCarrierNaturality g).hom ≫ (α_ _ _ _).inv ≫
      (algebraCarrierNaturality f).hom ▷ quasiCoherentModulesPseudofunctor.map g ≫
      (α_ _ _ _).hom := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext C
  apply ObjectProperty.hom_ext
  exact algebraCarrierInverseComp f.as.unop g.as.unop C.obj C.property

/-- The actual underlying quasi-coherent module is a strong
transformation. Its coherence follows from the proved canonical
comparison's original adjunction-unit normalization. -/
def algebraCarrierStrongTrans :
    Pseudofunctor.StrongTrans quasiCoherentSheafAlgebrasPseudofunctor
      quasiCoherentModulesPseudofunctor where
  app := algebraCarrierApp
  naturality := algebraCarrierNaturality
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have eq : η = 𝟙 _ := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := algebraCarrier_naturality_id
  naturality_comp := algebraCarrier_naturality_comp

/-- Forget only multiplication and unit in the ordinary algebra
descent datum, transporting its overlap maps by the canonical carrier
pullback isomorphisms. The objects remain the original local modules. -/
def algebraCarrierDescentData (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) : FppfModuleDescentData cover :=
  (strongTransDescentFunctor algebraCarrierStrongTrans cover.f).obj D

/-- Choose a global quasi-coherent module whose restriction recovers the carrier datum, using the
 proved effective module comparison. -/
private def algebraInverseCarrier (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objPreimage (algebraCarrierDescentData cover D)

/-- The actual global module produced by module effective descent of
the original ordinary local algebra datum. -/
def algebraDescendedCarrier (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) : X.Modules := (algebraInverseCarrier cover D).obj

/-- The chosen global carrier is quasi-coherent by module descent. -/
theorem algebraDescendedCarrier_quasiCoherent (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) : IsQuasiCoherentModule (algebraDescendedCarrier cover D) :=
  (algebraInverseCarrier cover D).property

/-- Displaying the chosen carrier together with its quasi-coherence gives the same module object
 through the identity isomorphism. -/
private def algebraCarrierToInverseIso (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    (⟨algebraDescendedCarrier cover D, algebraDescendedCarrier_quasiCoherent cover D⟩ :
      quasiCoherentModulesPseudofunctor.obj (.mk (op X))) ≅ algebraInverseCarrier cover D :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- The effective module-descent counit recovers the original local carrier datum from its chosen
 global preimage. -/
private def algebraInverseCarrierComparisonIso (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    (fppfModuleComparison cover).obj (algebraInverseCarrier cover D) ≅
      algebraCarrierDescentData cover D := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objObjPreimageIso (algebraCarrierDescentData cover D)

/-- The effective module-descent counit, with the actual global module
and its quasi-coherence displayed explicitly to keep computation small. -/
def algebraCarrierComparisonIso (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    (fppfModuleComparison cover).obj
      ⟨algebraDescendedCarrier cover D, algebraDescendedCarrier_quasiCoherent cover D⟩ ≅
      algebraCarrierDescentData cover D :=
  (fppfModuleComparison cover).mapIso (algebraCarrierToInverseIso cover D) ≪≫
    algebraInverseCarrierComparisonIso cover D

/-- On each original cover component the descended module is identified
with the original local algebra module by the effective module counit. -/
def algebraDescendedCarrierIso (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).obj (algebraDescendedCarrier cover D) ≅
      algebraUnderlyingModule (D.obj i).obj where
  hom := ((algebraCarrierComparisonIso cover D).hom.hom i).hom
  inv := ((algebraCarrierComparisonIso cover D).inv.hom i).hom
  hom_inv_id := congrArg (fun m => (m.hom i).hom) (algebraCarrierComparisonIso cover D).hom_inv_id
  inv_hom_id := congrArg (fun m => (m.hom i).hom) (algebraCarrierComparisonIso cover D).inv_hom_id

/-- The actual module overlap map induced by an ordinary algebra
transition; its local objects are the original algebra carriers. -/
def algebraDescentTransition (cover : FppfCover.{u,v} X) (D : FppfAlgebraDescentData cover)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).obj (algebraUnderlyingModule (D.obj i).obj) ⟶
      (Scheme.Modules.pullback r).obj (algebraUnderlyingModule (D.obj j).obj) :=
  ((algebraCarrierDescentData cover D).hom q p r hp hr).hom

/-- The module overlap map is the original algebra overlap map
conjugated by the proved canonical carrier comparisons. -/
theorem algebraDescentTransition_eq (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    algebraDescentTransition cover D q p r hp hr =
      (pullbackAlgebraUnderlyingModuleIso p (D.obj i).obj (D.obj i).property).hom ≫
        (algebraUnderlyingFunctor Y).map (D.hom q p r hp hr).hom ≫
        (pullbackAlgebraUnderlyingModuleIso r (D.obj j).obj (D.obj j).property).inv := rfl

/-- Forgetting the quasi-coherence predicates reads the overlap condition of a module-datum morphism
 as an equality of module maps. -/
private theorem algebraModuleDescent_raw_comm {Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {D E : FppfModuleDescentData cover} (m : D ⟶ E)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map (m.hom i).hom ≫ (E.hom q p r hp hr).hom =
      (D.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (m.hom j).hom :=
  congrArg (fun m => m.hom) (m.comm q p r hp hr)

/-- Read the overlap square of a comparison while its global module and descent datum are arbitrary. -/
private theorem moduleComparisonIso_comm {Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : X.Modules) (qc : IsQuasiCoherentModule M) (E : FppfModuleDescentData cover)
    (e : (fppfModuleComparison cover).obj ⟨M, qc⟩ ≅ E)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map (e.hom.hom i).hom ≫ (E.hom q p r hp hr).hom =
      RealizationFamilies.canonicalModuleTransition cover M qc q p r hp hr ≫
        (Scheme.Modules.pullback r).map (e.hom.hom j).hom :=
  algebraModuleDescent_raw_comm cover (D := (fppfModuleComparison cover).obj ⟨M, qc⟩)
    (E := E) e.hom q (i := i) (j := j) p r hp hr

/-- The actual effective module counit intertwines every original
overlap algebra transition with the canonical global module transition. -/
theorem algebraDescendedCarrierIso_comm (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map (algebraDescendedCarrierIso cover D i).hom ≫
      algebraDescentTransition cover D q p r hp hr =
    RealizationFamilies.canonicalModuleTransition cover (algebraDescendedCarrier cover D)
      (algebraDescendedCarrier_quasiCoherent cover D) q p r hp hr ≫
        (Scheme.Modules.pullback r).map (algebraDescendedCarrierIso cover D j).hom := by
  dsimp only [algebraDescendedCarrierIso, algebraDescentTransition]
  exact moduleComparisonIso_comm cover (algebraDescendedCarrier cover D)
    (algebraDescendedCarrier_quasiCoherent cover D) (algebraCarrierDescentData cover D)
    (algebraCarrierComparisonIso cover D) q (i := i) (j := j) p r hp hr

open RealizationFamilies

/-- The two actual module operations obtained by pulling back an
algebra's unit and multiplication through the canonical comparisons. -/
def algebraPullbackOperations {Y : Scheme.{u}} (f : Y ⟶ X) (C : Under X.sheaf)
    (qc : IsQuasiCoherentSheafAlgebra C) :
    ModuleAlgebraOperations ((Scheme.Modules.pullback f).obj (algebraUnderlyingModule C)) where
  unit := (unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map (algebraUnitMap C)
  mul := (quasiCoherentPullbackTensorIso f qc qc).inv ≫
    (Scheme.Modules.pullback f).map (algebraMulMap C)

/-- The canonical carrier comparison preserves the pulled-back unit. -/
theorem algebraPullbackOperations_unit {Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) (qc : IsQuasiCoherentSheafAlgebra C) :
    (algebraPullbackOperations f C qc).unit ≫
        (pullbackAlgebraUnderlyingModuleIso f C qc).hom =
      algebraUnitMap ((pullbackAlgebra f).obj C) := by
  change ((unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map (algebraUnitMap C)) ≫
    pullbackAlgebraUnderlyingMap f C = _
  rw [Category.assoc, pullbackAlgebraUnderlyingMap_unit, Iso.inv_hom_id_assoc]

/-- The canonical carrier comparison preserves pulled-back tensor
multiplication; no ring equations are taken as an extra premise. -/
theorem algebraPullbackOperations_mul {Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) (qc : IsQuasiCoherentSheafAlgebra C) :
    (algebraPullbackOperations f C qc).mul ≫
        (pullbackAlgebraUnderlyingModuleIso f C qc).hom =
      tensorModuleMap (pullbackAlgebraUnderlyingModuleIso f C qc).hom
        (pullbackAlgebraUnderlyingModuleIso f C qc).hom ≫
        algebraMulMap ((pullbackAlgebra f).obj C) := by
  change ((quasiCoherentPullbackTensorIso f qc qc).inv ≫
    (Scheme.Modules.pullback f).map (algebraMulMap C)) ≫ pullbackAlgebraUnderlyingMap f C = _
  rw [Category.assoc, pullbackAlgebraUnderlyingMap_mul]
  exact (quasiCoherentPullbackTensorIso f qc qc).inv_hom_id_assoc _

/-- The composite of two module maps preserving specified binary operations preserves those
 operations as well. -/
private theorem binary_operation_comp {Y : Scheme.{u}} {A B C : Y.Modules}
    (a : tensorModule A A ⟶ A) (b : tensorModule B B ⟶ B) (c : tensorModule C C ⟶ C)
    (f : A ⟶ B) (g : B ⟶ C)
    (hf : a ≫ f = tensorModuleMap f f ≫ b)
    (hg : b ≫ g = tensorModuleMap g g ≫ c) :
    a ≫ (f ≫ g) = tensorModuleMap (f ≫ g) (f ≫ g) ≫ c := by
  rw [← Category.assoc, hf, Category.assoc, hg, ← Category.assoc, ← tensorModuleMap_comp]

/-- The inverse of a module isomorphism preserves the binary operation whenever the forward map
 does. -/
private theorem binary_operation_inv {Y : Scheme.{u}} {A B : Y.Modules}
    (a : tensorModule A A ⟶ A) (b : tensorModule B B ⟶ B) (e : A ≅ B)
    (h : a ≫ e.hom = tensorModuleMap e.hom e.hom ≫ b) :
    b ≫ e.inv = tensorModuleMap e.inv e.inv ≫ a := by
  apply (cancel_mono e.hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h,
    ← Category.assoc, ← tensorModuleMap_comp, Iso.inv_hom_id,
    tensorModuleMap_id, Category.id_comp]

/-- The actual overlap algebra map preserves the local units under
the canonical underlying-module transport used in module descent. -/
theorem algebraDescentTransition_unit (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (unitModulePullbackIso p).inv ≫ (Scheme.Modules.pullback p).map (algebraUnitMap (D.obj i).obj) ≫
        algebraDescentTransition cover D q p r hp hr =
      (unitModulePullbackIso r).inv ≫ (Scheme.Modules.pullback r).map (algebraUnitMap (D.obj j).obj) := by
  let e := pullbackAlgebraUnderlyingModuleIso p (D.obj i).obj (D.obj i).property
  let g := pullbackAlgebraUnderlyingModuleIso r (D.obj j).obj (D.obj j).property
  let m := (algebraUnderlyingFunctor Y).map (D.hom q p r hp hr).hom
  change (algebraPullbackOperations p (D.obj i).obj (D.obj i).property).unit ≫
      algebraDescentTransition cover D q p r hp hr =
    (algebraPullbackOperations r (D.obj j).obj (D.obj j).property).unit
  rw [algebraDescentTransition_eq]
  change (algebraPullbackOperations p (D.obj i).obj (D.obj i).property).unit ≫
      (e.hom ≫ m ≫ g.inv) = _
  rw [← Category.assoc, ← Category.assoc, algebraPullbackOperations_unit, algebraUnderlyingMap_unit]
  change algebraUnitMap ((pullbackAlgebra r).obj (D.obj j).obj) ≫ g.inv =
    (algebraPullbackOperations r (D.obj j).obj (D.obj j).property).unit
  rw [← algebraPullbackOperations_unit r (D.obj j).obj (D.obj j).property,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The actual overlap algebra map preserves the local tensor
multiplications after the same canonical module transport. -/
theorem algebraDescentTransition_mul (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (quasiCoherentPullbackTensorIso p (D.obj i).property (D.obj i).property).inv ≫
      (Scheme.Modules.pullback p).map (algebraMulMap (D.obj i).obj) ≫
        algebraDescentTransition cover D q p r hp hr =
    tensorModuleMap (algebraDescentTransition cover D q p r hp hr)
      (algebraDescentTransition cover D q p r hp hr) ≫
      (quasiCoherentPullbackTensorIso r (D.obj j).property (D.obj j).property).inv ≫
        (Scheme.Modules.pullback r).map (algebraMulMap (D.obj j).obj) := by
  let a := algebraPullbackOperations p (D.obj i).obj (D.obj i).property
  let b := algebraPullbackOperations r (D.obj j).obj (D.obj j).property
  let e := pullbackAlgebraUnderlyingModuleIso p (D.obj i).obj (D.obj i).property
  let g := pullbackAlgebraUnderlyingModuleIso r (D.obj j).obj (D.obj j).property
  let m := (algebraUnderlyingFunctor Y).map (D.hom q p r hp hr).hom
  have hp' := algebraPullbackOperations_mul p (D.obj i).obj (D.obj i).property
  have hm := algebraUnderlyingMap_mul (D.hom q p r hp hr).hom
  have hr' := binary_operation_inv b.mul (algebraMulMap ((pullbackAlgebra r).obj (D.obj j).obj)) g
    (algebraPullbackOperations_mul r (D.obj j).obj (D.obj j).property)
  have first := binary_operation_comp a.mul
    (algebraMulMap ((pullbackAlgebra p).obj (D.obj i).obj))
    (algebraMulMap ((pullbackAlgebra r).obj (D.obj j).obj)) e.hom m hp' hm
  have whole := binary_operation_comp a.mul
    (algebraMulMap ((pullbackAlgebra r).obj (D.obj j).obj)) b.mul (e.hom ≫ m) g.inv first hr'
  rw [algebraDescentTransition_eq]
  exact whole

/-- The pullback-adjunction units of an fppf family jointly detect
sections of any quasi-coherent module on every open. The proof uses
faithfully flat affine neighborhoods and the original normalized affine
pullback comparison, followed by sheaf separatedness. -/
theorem section_eq_of_fppf_pullback (cover : FppfCover.{u,v} X)
    (M : X.Modules) (qc : IsQuasiCoherentModule M) (U : X.Opens)
    (a b : M.val.obj (op U))
    (eq : ∀ i, ((Scheme.Modules.pullbackPushforwardAdjunction (cover.f i)).unit.app M).val.app
      (op U) a =
      ((Scheme.Modules.pullbackPushforwardAdjunction (cover.f i)).unit.app M).val.app (op U) b) :
    a = b := by
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  obtain ⟨r, hxr, i, V, inside, faithful⟩ :=
    RealizationFamilies.fppf_faithfullyFlat_principal_neighborhood cover ⟨W, hW⟩ x hxW
  let R : X.affineOpens := ⟨X.basicOpen r, hW.basicOpen r⟩
  have hRU : R.1 ≤ U := (X.basicOpen_le r).trans hWU
  refine ⟨R.1, hRU, hxr, ?_⟩
  let f := cover.f i
  let ar := M.val.map (homOfLE hRU).op a
  let br := M.val.map (homOfLE hRU).op b
  let η := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val
  have na : η.app (op R.1) ar =
      ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M)).val.map
        (homOfLE hRU).op (η.app (op U) a) :=
    PresheafOfModules.naturality_apply η (homOfLE hRU).op a
  have nb : η.app (op R.1) br =
      ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M)).val.map
        (homOfLE hRU).op (η.app (op U) b) :=
    PresheafOfModules.naturality_apply η (homOfLE hRU).op b
  have localEq : affinePullbackSectionsMap f M R V inside ar =
      affinePullbackSectionsMap f M R V inside br := by
    rw [affinePullbackSectionsMap_apply, affinePullbackSectionsMap_apply]
    change ((Scheme.Modules.pullback f).obj M).val.map (homOfLE inside).op
        (η.app (op R.1) ar) =
      ((Scheme.Modules.pullback f).obj M).val.map (homOfLE inside).op (η.app (op R.1) br)
    rw [na, nb, eq i]
  letI : Algebra Γ(X, R.1) Γ(cover.X i, V.1) := (f.appLE R.1 V.1 inside).hom.toAlgebra
  letI : Module.FaithfullyFlat Γ(X, R.1) Γ(cover.X i, V.1) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp faithful
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := Γ(X, R.1))
    (B := Γ(cover.X i, V.1)) (M.val.obj (op R.1))
  apply (affinePullbackSectionsEquiv f M qc R V inside).injective
  exact (affinePullbackSectionsEquiv_unit f M qc R V inside ar).trans
    (localEq.trans (affinePullbackSectionsEquiv_unit f M qc R V inside br).symm)

/-- The canonical comparison into the direct image of a local algebra
module is the adjunction unit followed by the given local module
identification. This uses the original test-cover section maps. -/
def localAlgebraModuleMap {Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    {C : Under Y.sheaf} (e : (Scheme.Modules.pullback f).obj M ≅ algebraUnderlyingModule C) :
    M ⟶ algebraUnderlyingModule ((pushforwardAlgebra f).obj C) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
    (Scheme.Modules.pushforward f).map e.hom

/-- The adjoint of the local comparison is its corresponding direct-image module map. -/
private theorem localAlgebraModuleMap_homEquiv {Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    {C : Under Y.sheaf} (e : (Scheme.Modules.pullback f).obj M ≅ algebraUnderlyingModule C) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M _ e.hom =
      localAlgebraModuleMap f e := by
  simp only [Adjunction.homEquiv_unit, localAlgebraModuleMap]

/-- Local module identifications preserve the section detection of the
original fppf units. This is the separatedness used to reflect ring laws. -/
theorem section_eq_of_fppf_local_algebra (cover : FppfCover.{u,v} X)
    (M : X.Modules) (qc : IsQuasiCoherentModule M)
    (C : ∀ i, Under (cover.X i).sheaf)
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M ≅ algebraUnderlyingModule (C i))
    (U : X.Opens) (a b : M.val.obj (op U))
    (eq : ∀ i, (localAlgebraModuleMap (cover.f i) (e i)).val.app (op U) a =
      (localAlgebraModuleMap (cover.f i) (e i)).val.app (op U) b) : a = b := by
  apply section_eq_of_fppf_pullback cover M qc U a b
  intro i
  have localEq := congrArg
    (fun m => (e i).inv.val.app (op (cover.f i ⁻¹ᵁ U)) m) (eq i)
  have cancel (m : ((Scheme.Modules.pullback (cover.f i)).obj M).val.obj
      (op (cover.f i ⁻¹ᵁ U))) :
      (e i).inv.val.app (op (cover.f i ⁻¹ᵁ U))
        ((e i).hom.val.app (op (cover.f i ⁻¹ᵁ U)) m) = m :=
    congrArg (fun k => k.val.app (op (cover.f i ⁻¹ᵁ U)) m) (e i).hom_inv_id
  change (e i).inv.val.app (op (cover.f i ⁻¹ᵁ U))
      ((e i).hom.val.app (op (cover.f i ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction (cover.f i)).unit.app M).val.app
          (op U) a)) =
    (e i).inv.val.app (op (cover.f i ⁻¹ᵁ U))
      ((e i).hom.val.app (op (cover.f i ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction (cover.f i)).unit.app M).val.app
          (op U) b)) at localEq
  rw [cancel, cancel] at localEq
  exact localEq

/-- Ring equations descend from the actual local algebras once the
unit and multiplication maps have descended. These two compatibility
equations concern only the constructed module operations and original
local module comparisons; ring axioms are proved by fppf separatedness. -/
theorem ModuleAlgebraOperations.isCommRing_of_fppf {M : X.Modules}
    (A : ModuleAlgebraOperations M) (cover : FppfCover.{u,v} X)
    (qc : IsQuasiCoherentModule M) (C : ∀ i, Under (cover.X i).sheaf)
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M ≅ algebraUnderlyingModule (C i))
    (hunit : ∀ i, A.unit ≫ localAlgebraModuleMap (cover.f i) (e i) =
      algebraUnitMap ((pushforwardAlgebra (cover.f i)).obj (C i)))
    (hmul : ∀ i, A.mul ≫ localAlgebraModuleMap (cover.f i) (e i) =
      tensorModuleMap (localAlgebraModuleMap (cover.f i) (e i))
        (localAlgebraModuleMap (cover.f i) (e i)) ≫
          algebraMulMap ((pushforwardAlgebra (cover.f i)).obj (C i))) : A.IsCommRing where
  assoc U a b c := by
    apply section_eq_of_fppf_local_algebra cover M qc C e U.unop
    intro i
    let B := algebraOperations ((pushforwardAlgebra (cover.f i)).obj (C i))
    let m := localAlgebraModuleMap (cover.f i) (e i)
    change m.val.app U (A.product U (A.product U a b) c) =
      m.val.app U (A.product U a (A.product U b c))
    rw [A.map_product B m (hmul i), A.map_product B m (hmul i),
      A.map_product B m (hmul i), A.map_product B m (hmul i)]
    exact (algebraOperations_isCommRing _).assoc U _ _ _
  comm U a b := by
    apply section_eq_of_fppf_local_algebra cover M qc C e U.unop
    intro i
    let B := algebraOperations ((pushforwardAlgebra (cover.f i)).obj (C i))
    let m := localAlgebraModuleMap (cover.f i) (e i)
    change m.val.app U (A.product U a b) = m.val.app U (A.product U b a)
    rw [A.map_product B m (hmul i), A.map_product B m (hmul i)]
    exact (algebraOperations_isCommRing _).comm U _ _
  one_product U a := by
    apply section_eq_of_fppf_local_algebra cover M qc C e U.unop
    intro i
    let B := algebraOperations ((pushforwardAlgebra (cover.f i)).obj (C i))
    let m := localAlgebraModuleMap (cover.f i) (e i)
    change m.val.app U (A.product U (A.one U) a) = m.val.app U a
    rw [A.map_product B m (hmul i), A.map_one B m (hunit i)]
    exact (algebraOperations_isCommRing _).one_product U _

open RealizationFamilies

/-- Over the given composite the module comparison is the native composition map. -/
private theorem moduleCompositionIso_refl_hom {Y Z : Scheme.{u}} (f : Y ⟶ X)
    (g : Z ⟶ Y) (M : X.Modules) :
    (moduleCompositionIso f g (g ≫ f) rfl M).hom = (Scheme.Modules.pullbackComp g f).hom.app M := by
  simp [moduleCompositionIso, Scheme.Modules.pullbackCongr]

/-- Binary tensor pullback respects the canonical equal-composite
module identification. This is the tensor-source comparison for B.5. -/
theorem binaryTensorPullbackIso_composition
    {Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (eq : g ≫ f = q) (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) :
    (Scheme.Modules.pullback g).map (quasiCoherentPullbackTensorIso f hM hN).hom ≫
      (quasiCoherentPullbackTensorIso g hM.pullback hN.pullback).hom ≫
      tensorModuleMap (moduleCompositionIso f g q eq M).hom
        (moduleCompositionIso f g q eq N).hom =
      (moduleCompositionIso f g q eq (tensorModule M N)).hom ≫
        (quasiCoherentPullbackTensorIso q hM hN).hom := by
  subst q
  rw [moduleCompositionIso_refl_hom, moduleCompositionIso_refl_hom, moduleCompositionIso_refl_hom]
  exact pullbackTensorMap_comp f g M N

/-- The specified one-sided inverse cancellations turn the two comparison squares into the
 transported square. -/
private theorem tensor_comparison_square {C : Type (u+1)} [Category.{u} C]
    {A B A' B' T U : C} (cp : A ⟶ B) (cr : A' ⟶ B')
    (ip : A ⟶ T) (ir : A' ⟶ T) (irinv : T ⟶ A') (t : T ⟶ U)
    (kp : B ⟶ U) (kr : B' ⟶ U) (krinv : U ⟶ B')
    (cancelR : irinv ≫ ir = 𝟙 T) (cancelTensor : kr ≫ krinv = 𝟙 B')
    (compP : cp ≫ kp = ip ≫ t) (compR : cr ≫ kr = ir ≫ t) :
    (ip ≫ irinv) ≫ cr = cp ≫ (kp ≫ krinv) := by
  have recover : cr = (ir ≫ t) ≫ krinv := by
    rw [← compR, Category.assoc, cancelTensor, Category.comp_id]
  rw [recover]
  calc
    _ = ip ≫ (irinv ≫ ir) ≫ t ≫ krinv := by simp only [Category.assoc]
    _ = (ip ≫ t) ≫ krinv := by rw [cancelR]; simp only [Category.assoc, Category.id_comp]
    _ = _ := by rw [← compP]; simp only [Category.assoc]

/-- On an actual overlap the canonical transition of a binary tensor
is the tensor of the canonical module transitions. -/
theorem binaryTensorPullbackIso_canonicalTransition {Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover (tensorModule M N) (tensorModule_isQuasiCoherent hM hN)
        q p r hp hr ≫
      (Scheme.Modules.pullback r).map (quasiCoherentPullbackTensorIso (cover.f j) hM hN).hom ≫
      (quasiCoherentPullbackTensorIso r hM.pullback hN.pullback).hom =
    (Scheme.Modules.pullback p).map (quasiCoherentPullbackTensorIso (cover.f i) hM hN).hom ≫
      (quasiCoherentPullbackTensorIso p hM.pullback hN.pullback).hom ≫
      tensorModuleMap (canonicalModuleTransition cover M hM q p r hp hr)
        (canonicalModuleTransition cover N hN q p r hp hr) := by
  let ip := moduleCompositionIso (cover.f i) p q hp (tensorModule M N)
  let ir := moduleCompositionIso (cover.f j) r q hr (tensorModule M N)
  let kp := tensorModuleIso (moduleCompositionIso (cover.f i) p q hp M)
    (moduleCompositionIso (cover.f i) p q hp N)
  let kr := tensorModuleIso (moduleCompositionIso (cover.f j) r q hr M)
    (moduleCompositionIso (cover.f j) r q hr N)
  let cp := (Scheme.Modules.pullback p).map (quasiCoherentPullbackTensorIso (cover.f i) hM hN).hom ≫
    (quasiCoherentPullbackTensorIso p hM.pullback hN.pullback).hom
  let cr := (Scheme.Modules.pullback r).map (quasiCoherentPullbackTensorIso (cover.f j) hM hN).hom ≫
    (quasiCoherentPullbackTensorIso r hM.pullback hN.pullback).hom
  have compP : cp ≫ kp.hom = ip.hom ≫ (quasiCoherentPullbackTensorIso q hM hN).hom :=
    binaryTensorPullbackIso_composition (cover.f i) p q hp M N hM hN
  have compR : cr ≫ kr.hom = ir.hom ≫ (quasiCoherentPullbackTensorIso q hM hN).hom :=
    binaryTensorPullbackIso_composition (cover.f j) r q hr M N hM hN
  have square := tensor_comparison_square cp cr ip.hom ir.hom ir.inv
    (quasiCoherentPullbackTensorIso q hM hN).hom kp.hom kr.hom kr.inv
    ir.inv_hom_id kr.hom_inv_id compP compR
  rw [canonicalModuleTransition_eq_composition, canonicalModuleTransition_eq_composition,
    canonicalModuleTransition_eq_composition, tensorModuleMap_comp]
  exact square

/-- The tensor-source identification induced by an actual local
carrier identification, with canonical pullback comparison. -/
def binaryTensorCarrierIso {Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    (qc : IsQuasiCoherentModule M) {B : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ B) :
    (Scheme.Modules.pullback f).obj (tensorModule M M) ≅ tensorModule B B :=
  quasiCoherentPullbackTensorIso f qc qc ≪≫ tensorModuleIso e e

/-- Pulling back a tensor-carrier identification expands as the iterated canonical tensor comparison
 followed by the tensor of the pulled-back carrier map. -/
private theorem binaryTensorCarrierIso_pullback {Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) {M : X.Modules} (qc : IsQuasiCoherentModule M)
    {B : Y.Modules} (hB : IsQuasiCoherentModule B)
    (e : (Scheme.Modules.pullback f).obj M ≅ B) :
    (Scheme.Modules.pullback g).map (binaryTensorCarrierIso f qc e).hom ≫
      (quasiCoherentPullbackTensorIso g hB hB).hom =
    ((Scheme.Modules.pullback g).map (quasiCoherentPullbackTensorIso f qc qc).hom ≫
      (quasiCoherentPullbackTensorIso g qc.pullback qc.pullback).hom) ≫
      tensorModuleMap ((Scheme.Modules.pullback g).map e.hom)
        ((Scheme.Modules.pullback g).map e.hom) := by
  change (Scheme.Modules.pullback g).map
      ((quasiCoherentPullbackTensorIso f qc qc).hom ≫ tensorModuleMap e.hom e.hom) ≫
    pullbackTensorMap g B B = _
  rw [Functor.map_comp, Category.assoc, pullbackTensorMap_naturality]
  exact (Category.assoc _ _ _).symm

/-- Local carrier identifications satisfying the overlap equation give
the same overlap equation on the binary tensor source. -/
theorem binaryTensorCarrierIso_transition {Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {M : X.Modules} (qc : IsQuasiCoherentModule M)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    {B : (cover.X i).Modules} {C : (cover.X j).Modules}
    (hB : IsQuasiCoherentModule B) (hC : IsQuasiCoherentModule C)
    (e : (Scheme.Modules.pullback (cover.f i)).obj M ≅ B)
    (g : (Scheme.Modules.pullback (cover.f j)).obj M ≅ C)
    (d : (Scheme.Modules.pullback p).obj B ⟶ (Scheme.Modules.pullback r).obj C)
    (comm : (Scheme.Modules.pullback p).map e.hom ≫ d =
      canonicalModuleTransition cover M qc q p r hp hr ≫ (Scheme.Modules.pullback r).map g.hom) :
    canonicalModuleTransition cover (tensorModule M M) (tensorModule_isQuasiCoherent qc qc)
        q p r hp hr ≫
      ((Scheme.Modules.pullback r).map (binaryTensorCarrierIso (cover.f j) qc g).hom ≫
        (quasiCoherentPullbackTensorIso r hC hC).hom) =
    ((Scheme.Modules.pullback p).map (binaryTensorCarrierIso (cover.f i) qc e).hom ≫
      (quasiCoherentPullbackTensorIso p hB hB).hom) ≫ tensorModuleMap d d := by
  rw [binaryTensorCarrierIso_pullback, binaryTensorCarrierIso_pullback]
  let cp := (Scheme.Modules.pullback p).map (quasiCoherentPullbackTensorIso (cover.f i) qc qc).hom ≫
    (quasiCoherentPullbackTensorIso p qc.pullback qc.pullback).hom
  let cr := (Scheme.Modules.pullback r).map (quasiCoherentPullbackTensorIso (cover.f j) qc qc).hom ≫
    (quasiCoherentPullbackTensorIso r qc.pullback qc.pullback).hom
  let dp := (Scheme.Modules.pullback p).map e.hom
  let dr := (Scheme.Modules.pullback r).map g.hom
  let dt := canonicalModuleTransition cover M qc q p r hp hr
  have canonical : canonicalModuleTransition cover (tensorModule M M)
      (tensorModule_isQuasiCoherent qc qc) q p r hp hr ≫ cr = cp ≫ tensorModuleMap dt dt :=
    binaryTensorPullbackIso_canonicalTransition cover M M qc qc q p r hp hr
  have input : tensorModuleMap dp dp ≫ tensorModuleMap d d =
      tensorModuleMap dt dt ≫ tensorModuleMap dr dr := by
    rw [← tensorModuleMap_comp, comm, tensorModuleMap_comp]
  change canonicalModuleTransition cover (tensorModule M M) (tensorModule_isQuasiCoherent qc qc)
      q p r hp hr ≫ (cr ≫ tensorModuleMap dr dr) =
    (cp ≫ tensorModuleMap dp dp) ≫ tensorModuleMap d d
  rw [← Category.assoc, canonical, Category.assoc, ← input, ← Category.assoc]

/-- Compatible source and carrier comparisons transport an operation-preservation square to the
 conjugated local operations. -/
private theorem binary_operation_square {C : Type (u+1)} [Category.{u} C]
    {A A' B B' T T' V V' W W' : C}
    (a : A ⟶ B) (b : A' ⟶ B') (up : B ≅ T) (ur : B' ≅ T')
    (ep : V ≅ W) (er : V' ≅ W') (op : B ⟶ W) (oq : B' ⟶ W')
    (source : A ⟶ A') (target : V ⟶ V') (ds : T ⟶ T') (d : W ⟶ W')
    (sourceComm : source ≫ (b ≫ ur.hom) = (a ≫ up.hom) ≫ ds)
    (operationComm : up.inv ≫ op ≫ d = ds ≫ ur.inv ≫ oq)
    (carrierComm : ep.hom ≫ d = target ≫ er.hom) :
    (a ≫ op ≫ ep.inv) ≫ target = source ≫ (b ≫ oq ≫ er.inv) := by
  apply (cancel_mono er.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← carrierComm, Iso.inv_hom_id_assoc]
  have preserves : op ≫ d = up.hom ≫ ds ≫ ur.inv ≫ oq := by
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun m => up.hom ≫ m) operationComm
  calc
    _ = (a ≫ up.hom) ≫ ds ≫ ur.inv ≫ oq := by rw [preserves]; simp only [Category.assoc]
    _ = (source ≫ (b ≫ ur.hom)) ≫ ur.inv ≫ oq := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ ur.inv ≫ oq) sourceComm.symm
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- A local binary operation transported to the pullback of the global
tensor source, using only the given carrier isomorphism. -/
def conjugatedLocalBinary {Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    (qc : IsQuasiCoherentModule M) {B : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ B) (a : tensorModule B B ⟶ B) :
    (Scheme.Modules.pullback f).obj (tensorModule M M) ⟶ (Scheme.Modules.pullback f).obj M :=
  (binaryTensorCarrierIso f qc e).hom ≫ a ≫ e.inv

/-- Compatible local binary operations produce an actual global tensor
map by full faithfulness of quasi-coherent module descent. The input
compatibility is the original overlap preservation equation. -/
theorem exists_binaryOperation_of_fppf
    (cover : FppfCover.{u,v} X) {M : X.Modules} (qc : IsQuasiCoherentModule M)
    (B : ∀ i, (cover.X i).Modules) (hB : ∀ i, IsQuasiCoherentModule (B i))
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M ≅ B i)
    (a : ∀ i, tensorModule (B i) (B i) ⟶ B i)
    (d : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (_hp : p ≫ cover.f i = q) (_hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).obj (B i) ⟶ (Scheme.Modules.pullback r).obj (B j))
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (e i).hom ≫ d q p r hp hr =
        canonicalModuleTransition cover M qc q p r hp hr ≫
          (Scheme.Modules.pullback r).map (e j).hom)
    (preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (quasiCoherentPullbackTensorIso p (hB i) (hB i)).inv ≫
        (Scheme.Modules.pullback p).map (a i) ≫ d q p r hp hr =
      tensorModuleMap (d q p r hp hr) (d q p r hp hr) ≫
        (quasiCoherentPullbackTensorIso r (hB j) (hB j)).inv ≫
          (Scheme.Modules.pullback r).map (a j)) :
    ∃ global : tensorModule M M ⟶ M, ∀ i,
      (quasiCoherentPullbackTensorIso (cover.f i) qc qc).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map global ≫ (e i).hom =
      tensorModuleMap (e i).hom (e i).hom ≫ a i := by
  have compatible : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (conjugatedLocalBinary (cover.f i) qc (e i) (a i)) ≫
        canonicalModuleTransition cover M qc q p r hp hr =
      canonicalModuleTransition cover (tensorModule M M) (tensorModule_isQuasiCoherent qc qc)
        q p r hp hr ≫
          (Scheme.Modules.pullback r).map (conjugatedLocalBinary (cover.f j) qc (e j) (a j)) := by
    intro Y q i j p r hp hr
    have square := binary_operation_square
      ((Scheme.Modules.pullback p).map (binaryTensorCarrierIso (cover.f i) qc (e i)).hom)
      ((Scheme.Modules.pullback r).map (binaryTensorCarrierIso (cover.f j) qc (e j)).hom)
      (quasiCoherentPullbackTensorIso p (hB i) (hB i))
      (quasiCoherentPullbackTensorIso r (hB j) (hB j))
      ((Scheme.Modules.pullback p).mapIso (e i)) ((Scheme.Modules.pullback r).mapIso (e j))
      ((Scheme.Modules.pullback p).map (a i)) ((Scheme.Modules.pullback r).map (a j))
      (canonicalModuleTransition cover (tensorModule M M) (tensorModule_isQuasiCoherent qc qc)
        q p r hp hr) (canonicalModuleTransition cover M qc q p r hp hr)
      (tensorModuleMap (d q p r hp hr) (d q p r hp hr)) (d q p r hp hr)
      (binaryTensorCarrierIso_transition cover qc q p r hp hr (hB i) (hB j) (e i) (e j)
        (d q p r hp hr) (comm q p r hp hr))
      (preserves q p r hp hr) (comm q p r hp hr)
    simpa only [conjugatedLocalBinary, Functor.map_comp] using square
  obtain ⟨global, recovers⟩ := exists_moduleMap_of_fppf_compatible cover
    (tensorModule_isQuasiCoherent qc qc) qc
    (fun i => conjugatedLocalBinary (cover.f i) qc (e i) (a i)) compatible
  refine ⟨global, fun i => ?_⟩
  rw [recovers i]
  simp only [conjugatedLocalBinary, binaryTensorCarrierIso, Iso.trans_hom,
    tensorModuleIso, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rfl

/-- The canonical unit-module identifications for two successive pullbacks agree with the composite
 pullback, including its specified map equality. -/
private theorem unitPullback_composition {Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X) (eq : g ≫ f = q) :
    (Scheme.Modules.pullback g).map (unitModulePullbackIso f).hom ≫
      (unitModulePullbackIso g).hom =
    (moduleCompositionIso f g q eq (unitModule X)).hom ≫ (unitModulePullbackIso q).hom := by
  subst q
  simp only [moduleCompositionIso, Iso.trans_hom, Scheme.Modules.pullbackCongr, eqToIso_refl]
  exact unitModulePullbackIso_comp f g

/-- The canonical overlap transition of the unit module agrees with its local pullback
 identifications on both sides. -/
private theorem unitPullback_transition {Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover (unitModule X) (unitModule_isQuasiCoherent X) q p r hp hr ≫
      ((Scheme.Modules.pullback r).map (unitModulePullbackIso (cover.f j)).hom ≫
        (unitModulePullbackIso r).hom) =
    (Scheme.Modules.pullback p).map (unitModulePullbackIso (cover.f i)).hom ≫
      (unitModulePullbackIso p).hom := by
  rw [unitPullback_composition (cover.f j) r q hr,
    canonicalModuleTransition_eq_composition]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (unitPullback_composition (cover.f i) p q hp).symm

/-- Compatible specified sections descend through the same carrier
module comparison. This is the nullary unit-operation case of B.5. -/
theorem exists_unitOperation_of_fppf
    (cover : FppfCover.{u,v} X) {M : X.Modules} (qc : IsQuasiCoherentModule M)
    (B : ∀ i, (cover.X i).Modules)
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M ≅ B i)
    (a : ∀ i, unitModule (cover.X i) ⟶ B i)
    (d : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (_hp : p ≫ cover.f i = q) (_hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).obj (B i) ⟶ (Scheme.Modules.pullback r).obj (B j))
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (e i).hom ≫ d q p r hp hr =
        canonicalModuleTransition cover M qc q p r hp hr ≫
          (Scheme.Modules.pullback r).map (e j).hom)
    (preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (unitModulePullbackIso p).inv ≫ (Scheme.Modules.pullback p).map (a i) ≫ d q p r hp hr =
        (unitModulePullbackIso r).inv ≫ (Scheme.Modules.pullback r).map (a j)) :
    ∃ global : unitModule X ⟶ M, ∀ i,
      (unitModulePullbackIso (cover.f i)).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map global ≫ (e i).hom = a i := by
  let localMap := fun i => (unitModulePullbackIso (cover.f i)).hom ≫ a i ≫ (e i).inv
  have compatible : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (localMap i) ≫
        canonicalModuleTransition cover M qc q p r hp hr =
      canonicalModuleTransition cover (unitModule X) (unitModule_isQuasiCoherent X) q p r hp hr ≫
        (Scheme.Modules.pullback r).map (localMap j) := by
    intro Y q i j p r hp hr
    have source := (unitPullback_transition cover q p r hp hr).trans
      (Category.comp_id _).symm
    have operation := (preserves q p r hp hr).trans (Category.id_comp _).symm
    have square := binary_operation_square
      ((Scheme.Modules.pullback p).map (unitModulePullbackIso (cover.f i)).hom)
      ((Scheme.Modules.pullback r).map (unitModulePullbackIso (cover.f j)).hom)
      (unitModulePullbackIso p) (unitModulePullbackIso r)
      ((Scheme.Modules.pullback p).mapIso (e i)) ((Scheme.Modules.pullback r).mapIso (e j))
      ((Scheme.Modules.pullback p).map (a i)) ((Scheme.Modules.pullback r).map (a j))
      (canonicalModuleTransition cover (unitModule X) (unitModule_isQuasiCoherent X) q p r hp hr)
      (canonicalModuleTransition cover M qc q p r hp hr) (𝟙 _) (d q p r hp hr)
      source operation (comm q p r hp hr)
    simpa only [localMap, Functor.map_comp] using square
  obtain ⟨global, recovers⟩ := exists_moduleMap_of_fppf_compatible cover
    (unitModule_isQuasiCoherent X) qc localMap compatible
  refine ⟨global, fun i => ?_⟩
  rw [recovers i]
  simp only [localMap, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The descended pullback-unit equation is the actual unit square
for the corresponding direct-image module map. -/
theorem unit_localAlgebraModuleMap {Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    {C : Under Y.sheaf} (e : (Scheme.Modules.pullback f).obj M ≅ algebraUnderlyingModule C)
    (unit : unitModule X ⟶ M)
    (recovers : (unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map unit ≫ e.hom =
      algebraUnitMap C) :
    unit ≫ localAlgebraModuleMap f e = algebraUnitMap ((pushforwardAlgebra f).obj C) := by
  have h : (Scheme.Modules.pullback f).map unit ≫ e.hom =
      (unitModulePullbackIso f).hom ≫ algebraUnitMap C := by
    have h := congrArg (fun m => (unitModulePullbackIso f).hom ≫ m) recovers
    simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h
  have mapped := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (unitModule X) (algebraUnderlyingModule C)) h
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    unitModulePullbackIso_homEquiv, localAlgebraModuleMap_homEquiv f e] at mapped
  exact mapped.trans (algebraUnitMap_pushforward f C).symm

/-- The descended pullback multiplication equation is the actual
tensor multiplication square for the direct-image module map. -/
theorem mul_localAlgebraModuleMap {Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    (qc : IsQuasiCoherentModule M) {C : Under Y.sheaf}
    (e : (Scheme.Modules.pullback f).obj M ≅ algebraUnderlyingModule C)
    (mul : tensorModule M M ⟶ M)
    (recovers : (quasiCoherentPullbackTensorIso f qc qc).inv ≫
      (Scheme.Modules.pullback f).map mul ≫ e.hom =
        tensorModuleMap e.hom e.hom ≫ algebraMulMap C) :
    mul ≫ localAlgebraModuleMap f e =
      tensorModuleMap (localAlgebraModuleMap f e) (localAlgebraModuleMap f e) ≫
        algebraMulMap ((pushforwardAlgebra f).obj C) := by
  have h : (Scheme.Modules.pullback f).map mul ≫ e.hom =
      pullbackTensorMap f M M ≫ tensorModuleMap e.hom e.hom ≫ algebraMulMap C := by
    have h := congrArg (fun m => (quasiCoherentPullbackTensorIso f qc qc).hom ≫ m) recovers
    simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h
  have mapped := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (tensorModule M M) (algebraUnderlyingModule C)) h
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    pullbackTensorMap_homEquiv, localAlgebraModuleMap_homEquiv f e] at mapped
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (pushforwardTensorMap f _ _) _ _,
    ← pushforwardTensorMap_naturality] at mapped
  simpa only [localAlgebraModuleMap, tensorModuleMap_comp, algebraMulMap_pushforward,
    Category.assoc] using mapped

/-- A module map from reconstructed operations to an actual algebra,
preserving its two operations, is an actual algebra sheaf map. This is
the local comparison used in the algebra descent counit. -/
def ModuleAlgebraOperations.toActualAlgebraHom {M : X.Modules}
    (A : ModuleAlgebraOperations M) (h : A.IsCommRing) {D : Under X.sheaf}
    (m : M ⟶ algebraUnderlyingModule D)
    (hunit : A.unit ≫ m = algebraUnitMap D)
    (hmul : A.mul ≫ m = tensorModuleMap m m ≫ algebraMulMap D) :
    A.sheafAlgebra h ⟶ D :=
  Under.homMk
    { val :=
        { app := fun U => by
            letI := A.sectionCommRing h U
            exact CommRingCat.ofHom
              { toFun := fun a => m.val.app U a
                map_one' := by
                  have eq := A.map_one (algebraOperations D) m hunit U
                  rw [algebraOperations_one] at eq
                  exact eq
                map_mul' := by
                  intro a b
                  have eq := A.map_product (algebraOperations D) m hmul U a b
                  rw [algebraOperations_product] at eq
                  exact eq
                map_zero' := map_zero _
                map_add' := map_add _ }
          naturality := by
            intro U V i
            ext a
            exact PresheafOfModules.naturality_apply m.val i a } }
    (by
      change A.structureMap h ≫ _ = (D.hom : X.sheaf ⟶ D.right)
      apply CategoryTheory.Sheaf.hom_ext
      ext U r
      letI := A.sectionCommRing h U
      letI := A.sectionAlgebra h U
      change m.val.app U (algebraMap (X.presheaf.obj U) (M.val.obj U) r) =
        (D.hom.val.app U) r
      rw [A.sectionAlgebra_algebraMap h U]
      exact congrArg (fun p : unitModule X ⟶ algebraUnderlyingModule D => p.val.app U r) hunit)

/-- The actual local comparison retains the original module map on
every open section; the simp direction removes only reconstruction. -/
@[simp] theorem ModuleAlgebraOperations.toActualAlgebraHom_app {M : X.Modules}
    (A : ModuleAlgebraOperations M) (h : A.IsCommRing) {D : Under X.sheaf}
    (m : M ⟶ algebraUnderlyingModule D)
    (hunit : A.unit ≫ m = algebraUnitMap D)
    (hmul : A.mul ≫ m = tensorModuleMap m m ≫ algebraMulMap D)
    (U : X.Opensᵒᵖ) (a : M.val.obj U) :
    (A.toActualAlgebraHom h m hunit hmul).right.val.app U a = m.val.app U a := rfl

/-- A local carrier isomorphism preserving the reconstructed operations
recovers an actual algebra isomorphism, with no inverse-ring premise. -/
def ModuleAlgebraOperations.toActualAlgebraIso {M : X.Modules}
    (A : ModuleAlgebraOperations M) (h : A.IsCommRing) {D : Under X.sheaf}
    (e : M ≅ algebraUnderlyingModule D)
    (hunit : A.unit ≫ e.hom = algebraUnitMap D)
    (hmul : A.mul ≫ e.hom = tensorModuleMap e.hom e.hom ≫ algebraMulMap D) :
    A.sheafAlgebra h ≅ D := by
  let g := A.toActualAlgebraHom h e.hom hunit hmul
  let E := A.underlyingModuleIso h ≪≫ e
  have mapg : (algebraUnderlyingFunctor X).map g = E.hom := by
    ext U a
    rfl
  apply algebraIsoOfUnitMul E
  · rw [← mapg]
    exact algebraUnderlyingMap_unit g
  · rw [← mapg]
    exact algebraUnderlyingMap_mul g

/-- The algebra-reconstruction core after actual module descent.
Local algebra unit and multiplication preservation supply global module
operations by full faithfulness; their ring laws are reflected, rather
than assumed. The returned actual algebra and its original direct-image
maps recover every given module comparison.

The carrier, its local isomorphisms and their overlap equation are the
output of module effective descent. Unit and multiplication preservation
are the equations of the original local algebra transition maps. -/
theorem exists_algebra_of_fppf_module_comparisons
    (cover : FppfCover.{u,v} X) (M : X.Modules) (qc : IsQuasiCoherentModule M)
    (C : ∀ i, Under (cover.X i).sheaf) (hC : ∀ i, IsQuasiCoherentSheafAlgebra (C i))
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M ≅ algebraUnderlyingModule (C i))
    (d : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (_hp : p ≫ cover.f i = q) (_hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).obj (algebraUnderlyingModule (C i)) ⟶
        (Scheme.Modules.pullback r).obj (algebraUnderlyingModule (C j)))
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (e i).hom ≫ d q p r hp hr =
        canonicalModuleTransition cover M qc q p r hp hr ≫ (Scheme.Modules.pullback r).map (e j).hom)
    (unit_preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (unitModulePullbackIso p).inv ≫ (Scheme.Modules.pullback p).map (algebraUnitMap (C i)) ≫
        d q p r hp hr =
      (unitModulePullbackIso r).inv ≫ (Scheme.Modules.pullback r).map (algebraUnitMap (C j)))
    (mul_preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (quasiCoherentPullbackTensorIso p (hC i) (hC i)).inv ≫
        (Scheme.Modules.pullback p).map (algebraMulMap (C i)) ≫ d q p r hp hr =
      tensorModuleMap (d q p r hp hr) (d q p r hp hr) ≫
        (quasiCoherentPullbackTensorIso r (hC j) (hC j)).inv ≫
          (Scheme.Modules.pullback r).map (algebraMulMap (C j))) :
    ∃ (A : Under X.sheaf) (_qc : IsQuasiCoherentSheafAlgebra A)
      (comparison : algebraUnderlyingModule A ≅ M)
      (localMap : ∀ i, A ⟶ (pushforwardAlgebra (cover.f i)).obj (C i)),
      ∀ i, (algebraUnderlyingFunctor X).map (localMap i) =
        comparison.hom ≫ localAlgebraModuleMap (cover.f i) (e i) := by
  obtain ⟨unit, unit_recovers⟩ := exists_unitOperation_of_fppf cover qc
    (fun i => algebraUnderlyingModule (C i)) e (fun i => algebraUnitMap (C i))
    d comm unit_preserves
  obtain ⟨mul, mul_recovers⟩ := exists_binaryOperation_of_fppf cover qc
    (fun i => algebraUnderlyingModule (C i)) hC e (fun i => algebraMulMap (C i))
    d comm mul_preserves
  let ops : ModuleAlgebraOperations M := ⟨unit, mul⟩
  have hu : ∀ i, ops.unit ≫ localAlgebraModuleMap (cover.f i) (e i) =
      algebraUnitMap ((pushforwardAlgebra (cover.f i)).obj (C i)) :=
    fun i => unit_localAlgebraModuleMap (cover.f i) (e i) unit (unit_recovers i)
  have hm : ∀ i, ops.mul ≫ localAlgebraModuleMap (cover.f i) (e i) =
      tensorModuleMap (localAlgebraModuleMap (cover.f i) (e i))
        (localAlgebraModuleMap (cover.f i) (e i)) ≫
          algebraMulMap ((pushforwardAlgebra (cover.f i)).obj (C i)) :=
    fun i => mul_localAlgebraModuleMap (cover.f i) qc (e i) mul (mul_recovers i)
  have laws := ops.isCommRing_of_fppf cover qc C e hu hm
  refine ⟨ops.sheafAlgebra laws, ops.isQuasiCoherentSheafAlgebra laws qc,
    ops.underlyingModuleIso laws,
    fun i => ops.toActualAlgebraHom laws (localAlgebraModuleMap (cover.f i) (e i)) (hu i) (hm i), ?_⟩
  intro i
  ext U a
  rfl

/-- A descended module map is an actual algebra map when its original
local maps are algebra maps. Multiplication and unit preservation are
reflected on sections using the original fppf module comparisons. -/
theorem exists_algebraHom_of_fppf_module_map
    (cover : FppfCover.{u,v} X) {C D : Under X.sheaf}
    (qcD : IsQuasiCoherentSheafAlgebra D)
    (localAlgebra : ∀ i, Under (cover.X i).sheaf)
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj (algebraUnderlyingModule D) ≅
      algebraUnderlyingModule (localAlgebra i))
    (target : ∀ i, D ⟶ (pushforwardAlgebra (cover.f i)).obj (localAlgebra i))
    (target_recovers : ∀ i, (algebraUnderlyingFunctor X).map (target i) =
      localAlgebraModuleMap (cover.f i) (e i))
    (source : ∀ i, C ⟶ (pushforwardAlgebra (cover.f i)).obj (localAlgebra i))
    (m : algebraUnderlyingModule C ⟶ algebraUnderlyingModule D)
    (recovers : ∀ i, m ≫ localAlgebraModuleMap (cover.f i) (e i) =
      algebraUnderlyingDirectImageMap (cover.f i) (source i)) :
    ∃ f : C ⟶ D, (algebraUnderlyingFunctor X).map f = m ∧
      ∀ i, f ≫ target i = source i := by
  have recovers_section (i : cover.I₀) (U : X.Opensᵒᵖ) (a : C.right.val.obj U) :
      (localAlgebraModuleMap (cover.f i) (e i)).val.app U (m.val.app U a) =
        (source i).right.val.app U a :=
    congrArg (fun k : algebraUnderlyingModule C ⟶
      algebraUnderlyingModule ((pushforwardAlgebra (cover.f i)).obj (localAlgebra i)) =>
        k.val.app U a) (recovers i)
  have tar (i : cover.I₀) (U : X.Opensᵒᵖ) (a : D.right.val.obj U) :
      (localAlgebraModuleMap (cover.f i) (e i)).val.app U a = (target i).right.val.app U a :=
    congrArg (fun k : algebraUnderlyingModule D ⟶
      algebraUnderlyingModule ((pushforwardAlgebra (cover.f i)).obj (localAlgebra i)) =>
        k.val.app U a) (target_recovers i).symm
  have m_one (U : X.Opensᵒᵖ) : m.val.app U (1 : C.right.val.obj U) = (1 : D.right.val.obj U) := by
    apply section_eq_of_fppf_local_algebra cover (algebraUnderlyingModule D) qcD localAlgebra e U.unop
    intro i
    rw [recovers_section, tar]
    exact ((source i).right.val.app U).hom.map_one.trans
      ((target i).right.val.app U).hom.map_one.symm
  have m_mul (U : X.Opensᵒᵖ) (a b : C.right.val.obj U) :
      m.val.app U (a * b) =
        (show D.right.val.obj U from m.val.app U a) * (show D.right.val.obj U from m.val.app U b) := by
    apply section_eq_of_fppf_local_algebra cover (algebraUnderlyingModule D) qcD localAlgebra e U.unop
    intro i
    rw [recovers_section, tar, map_mul, map_mul]
    rw [← tar i U (m.val.app U a), ← tar i U (m.val.app U b),
      recovers_section i U a, recovers_section i U b]
  let f : C ⟶ D := Under.homMk
    { val :=
        { app := fun U => CommRingCat.ofHom
            { toFun := m.val.app U
              map_one' := m_one U
              map_mul' := m_mul U
              map_zero' := map_zero _
              map_add' := map_add _ }
          naturality := by
            intro U V i
            ext a
            exact PresheafOfModules.naturality_apply m.val i a } }
    (by
      change (C.hom : X.sheaf ⟶ C.right) ≫ _ = (D.hom : X.sheaf ⟶ D.right)
      apply CategoryTheory.Sheaf.hom_ext
      ext U r
      let r' : X.presheaf.obj U := r
      let cU : X.presheaf.obj U ⟶ C.right.val.obj U := C.hom.val.app U
      let dU : X.presheaf.obj U ⟶ D.right.val.obj U := D.hom.val.app U
      have scalar := (m.val.app U).hom.map_smul r' (1 : C.right.val.obj U)
      change m.val.app U (show C.right.val.obj U from cU r' * (1 : C.right.val.obj U)) =
        (show D.right.val.obj U from dU r' *
          (show D.right.val.obj U from m.val.app U (1 : C.right.val.obj U))) at scalar
      rw [mul_one, m_one U, mul_one] at scalar
      exact scalar)
  refine ⟨f, ?_, fun i => ?_⟩
  · ext U a
    rfl
  · apply Under.UnderMorphism.ext
    apply Sheaf.hom_ext
    ext U a
    change (target i).right.val.app U (m.val.app U a) = (source i).right.val.app U a
    rw [← tar i U]
    exact recovers_section i U a

/-- Convert an actual local algebra map to the module map between the
two global carrier pullbacks, using the original local carrier counit. -/
def localAlgebraMapAsModule {Y : Scheme.{u}} (f : Y ⟶ X) {C D : Under X.sheaf}
    {B : Under Y.sheaf}
    (e : (Scheme.Modules.pullback f).obj (algebraUnderlyingModule D) ≅ algebraUnderlyingModule B)
    (g : C ⟶ (pushforwardAlgebra f).obj B) :
    (Scheme.Modules.pullback f).obj (algebraUnderlyingModule C) ⟶
      (Scheme.Modules.pullback f).obj (algebraUnderlyingModule D) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (algebraUnderlyingDirectImageMap f g) ≫ e.inv

/-- Recovering a module map after pullback implies that its global adjoint agrees with the original
 direct-image algebra map on carriers. -/
private theorem localAlgebraMapAsModule_recovers {Y : Scheme.{u}} (f : Y ⟶ X)
    {C D : Under X.sheaf} {B : Under Y.sheaf}
    (e : (Scheme.Modules.pullback f).obj (algebraUnderlyingModule D) ≅ algebraUnderlyingModule B)
    (g : C ⟶ (pushforwardAlgebra f).obj B)
    (m : algebraUnderlyingModule C ⟶ algebraUnderlyingModule D)
    (recovers : (Scheme.Modules.pullback f).map m = localAlgebraMapAsModule f e g) :
    m ≫ localAlgebraModuleMap f e = algebraUnderlyingDirectImageMap f g := by
  have h : (Scheme.Modules.pullback f).map m ≫ e.hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
        (algebraUnderlyingDirectImageMap f g) := by
    rw [recovers]
    simp only [localAlgebraMapAsModule, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have mapped := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (algebraUnderlyingModule C) (algebraUnderlyingModule B)) h
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply] at mapped
  exact mapped

/-- The actual direct-image algebra comparisons detect equality of
global algebra maps whenever they recover the fppf module counits. -/
theorem algebraHom_eq_of_fppf_local_comparisons
    (cover : FppfCover.{u,v} X) {C D : Under X.sheaf}
    (qcD : IsQuasiCoherentSheafAlgebra D)
    (localAlgebra : ∀ i, Under (cover.X i).sheaf)
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj (algebraUnderlyingModule D) ≅
      algebraUnderlyingModule (localAlgebra i))
    (target : ∀ i, D ⟶ (pushforwardAlgebra (cover.f i)).obj (localAlgebra i))
    (target_recovers : ∀ i, (algebraUnderlyingFunctor X).map (target i) =
      localAlgebraModuleMap (cover.f i) (e i))
    {a b : C ⟶ D} (eq : ∀ i, a ≫ target i = b ≫ target i) : a = b := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext U x
  apply section_eq_of_fppf_local_algebra cover (algebraUnderlyingModule D) qcD localAlgebra e U.unop
  intro i
  have tar (y : D.right.val.obj U) :
      (localAlgebraModuleMap (cover.f i) (e i)).val.app U y = (target i).right.val.app U y :=
    congrArg (fun k : algebraUnderlyingModule D ⟶
      algebraUnderlyingModule ((pushforwardAlgebra (cover.f i)).obj (localAlgebra i)) =>
        k.val.app U y) (target_recovers i).symm
  rw [tar, tar]
  exact congrArg (fun k : C ⟶ (pushforwardAlgebra (cover.f i)).obj (localAlgebra i) =>
    k.right.val.app U x) (eq i)

/-- Every compatible family of actual local algebra maps has a unique
global algebra map. The module map is generated by module full
faithfulness; algebra preservation is reflected from the original maps.
The compatibility condition is the module image of the overlap algebra
square, expressed using the canonical global module transitions. -/
theorem existsUnique_algebraHom_of_fppf_local_maps
    (cover : FppfCover.{u,v} X) {C D : Under X.sheaf}
    (qcC : IsQuasiCoherentSheafAlgebra C) (qcD : IsQuasiCoherentSheafAlgebra D)
    (localAlgebra : ∀ i, Under (cover.X i).sheaf)
    (e : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj (algebraUnderlyingModule D) ≅
      algebraUnderlyingModule (localAlgebra i))
    (target : ∀ i, D ⟶ (pushforwardAlgebra (cover.f i)).obj (localAlgebra i))
    (target_recovers : ∀ i, (algebraUnderlyingFunctor X).map (target i) =
      localAlgebraModuleMap (cover.f i) (e i))
    (source : ∀ i, C ⟶ (pushforwardAlgebra (cover.f i)).obj (localAlgebra i))
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (localAlgebraMapAsModule (cover.f i) (e i) (source i)) ≫
        canonicalModuleTransition cover (algebraUnderlyingModule D) qcD q p r hp hr =
      canonicalModuleTransition cover (algebraUnderlyingModule C) qcC q p r hp hr ≫
        (Scheme.Modules.pullback r).map (localAlgebraMapAsModule (cover.f j) (e j) (source j))) :
    ∃! f : C ⟶ D, ∀ i, f ≫ target i = source i := by
  obtain ⟨m, recovers⟩ := exists_moduleMap_of_fppf_compatible cover qcC qcD
    (fun i => localAlgebraMapAsModule (cover.f i) (e i) (source i)) comm
  obtain ⟨f, _, recovers⟩ := exists_algebraHom_of_fppf_module_map cover qcD localAlgebra e
    target target_recovers source m
    (fun i => localAlgebraMapAsModule_recovers (cover.f i) (e i) (source i) m (recovers i))
  refine ⟨f, recovers, fun g hg => ?_⟩
  apply algebraHom_eq_of_fppf_local_comparisons cover qcD localAlgebra e target target_recovers
  intro i
  exact (hg i).trans (recovers i).symm

/-- Ordinary actual local algebra descent data generate a global
quasi-coherent algebra, its descended module comparison and the original
direct-image algebra maps. Unit, multiplication and ring equations are
all constructed from the local datum and effective module descent. -/
theorem exists_algebra_of_fppf_descentData (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    ∃ (A : Under X.sheaf) (_qc : IsQuasiCoherentSheafAlgebra A)
      (comparison : algebraUnderlyingModule A ≅ algebraDescendedCarrier cover D)
      (localMap : ∀ i, A ⟶ (pushforwardAlgebra (cover.f i)).obj (D.obj i).obj),
      ∀ i, (algebraUnderlyingFunctor X).map (localMap i) =
        comparison.hom ≫ localAlgebraModuleMap (cover.f i) (algebraDescendedCarrierIso cover D i) :=
  exists_algebra_of_fppf_module_comparisons cover (algebraDescendedCarrier cover D)
    (algebraDescendedCarrier_quasiCoherent cover D) (fun i => (D.obj i).obj)
    (fun i => (D.obj i).property) (algebraDescendedCarrierIso cover D)
    (algebraDescentTransition cover D) (algebraDescendedCarrierIso_comm cover D)
    (algebraDescentTransition_unit cover D) (algebraDescentTransition_mul cover D)

/-- Stores a reconstructed quasi-coherent algebra, its descended carrier identification, and the
 local algebra maps recovering the module comparisons. -/
private structure AlgebraDescentConstruction (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) where
  algebra : Under X.sheaf
  quasiCoherent : IsQuasiCoherentSheafAlgebra algebra
  carrier : algebraUnderlyingModule algebra ≅ algebraDescendedCarrier cover D
  localMap : ∀ i, algebra ⟶ (pushforwardAlgebra (cover.f i)).obj (D.obj i).obj
  recovers : ∀ i, (algebraUnderlyingFunctor X).map (localMap i) =
    carrier.hom ≫ localAlgebraModuleMap (cover.f i) (algebraDescendedCarrierIso cover D i)

/-- Descent of multiplication and unit supplies the reconstructed algebra and all local recovery
 maps in the internal construction record. -/
private theorem algebraDescentConstruction_nonempty (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) : Nonempty (AlgebraDescentConstruction cover D) := by
  obtain ⟨A, qc, e, localMap, recovers⟩ := exists_algebra_of_fppf_descentData cover D
  exact ⟨⟨A, qc, e, localMap, recovers⟩⟩

/-- Choose the internal reconstruction only from the proved existence of an algebra with the
 required local recovery maps. -/
private def algebraDescentConstruction (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) : AlgebraDescentConstruction cover D :=
  Classical.choice (algebraDescentConstruction_nonempty cover D)

/-- The actual global quasi-coherent algebra constructed from the
ordinary local algebra datum. The internal choice is supplied by the
proved multiplication-and-unit descent construction. -/
def algebraDescendedObject (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X)) :=
  ⟨(algebraDescentConstruction cover D).algebra, (algebraDescentConstruction cover D).quasiCoherent⟩

/-- The constructed algebra's original module is the actual descended
carrier, through the reconstruction's sectionwise identity comparison. -/
def algebraDescendedModuleIso (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    algebraUnderlyingModule (algebraDescendedObject cover D).obj ≅ algebraDescendedCarrier cover D :=
  (algebraDescentConstruction cover D).carrier

/-- The actual algebra maps into the direct images of the original
local algebras, produced while descending multiplication and unit. -/
def algebraDescendedLocalMap (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) (i : cover.I₀) :
    (algebraDescendedObject cover D).obj ⟶ (pushforwardAlgebra (cover.f i)).obj (D.obj i).obj :=
  (algebraDescentConstruction cover D).localMap i

/-- The constructed algebra's direct-image maps recover exactly the
original module descent comparisons, including the module reconstruction. -/
theorem algebraDescendedLocalMap_recovers (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) (i : cover.I₀) :
    (algebraUnderlyingFunctor X).map (algebraDescendedLocalMap cover D i) =
      (algebraDescendedModuleIso cover D).hom ≫
        localAlgebraModuleMap (cover.f i) (algebraDescendedCarrierIso cover D i) :=
  (algebraDescentConstruction cover D).recovers i

/-- Forgetting an actual algebra map reflects invertibility. Its
linear inverse preserves both algebra operations by cancellation. -/
instance algebraUnderlyingFunctor_reflectsIsomorphisms :
    (algebraUnderlyingFunctor X).ReflectsIsomorphisms where
  reflects {C D} f := by
    intro h
    let e := algebraIsoOfUnitMul (asIso ((algebraUnderlyingFunctor X).map f))
      (algebraUnderlyingMap_unit f) (algebraUnderlyingMap_mul f)
    have equal : e.hom = f := (algebraUnderlyingFunctor X).map_injective (by rfl)
    rw [← equal]
    infer_instance

/-- The canonical carrier comparison takes an actual algebra-adjoint
map to the module adjoint of its original direct-image map. -/
theorem algebraAdjoint_underlying {Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf} (g : A ⟶ (pushforwardAlgebra f).obj B) :
    pullbackAlgebraUnderlyingMap f A ≫
        (algebraUnderlyingFunctor Y).map (((pullbackAlgebraAdjunction f).homEquiv A B).symm g) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
        (algebraUnderlyingDirectImageMap f g) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, pullbackAlgebraUnderlyingMap_homEquiv]
  change algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app A) ≫
      (Scheme.Modules.pushforward f).map
        ((algebraUnderlyingFunctor Y).map (((pullbackAlgebraAdjunction f).homEquiv A B).symm g)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
      (algebraUnderlyingModule A) (algebraUnderlyingModule B))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
        (algebraUnderlyingModule A) (algebraUnderlyingModule B)).symm
        (algebraUnderlyingDirectImageMap f g))
  rw [Equiv.apply_symm_apply, ← algebraUnderlyingDirectImageMap_comp_right]
  have eq := ((pullbackAlgebraAdjunction f).homEquiv A B).apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at eq
  exact congrArg (algebraUnderlyingDirectImageMap f) eq

/-- An actual direct-image algebra comparison whose module adjoint is
an isomorphism recovers an actual algebra-pullback isomorphism. The
canonical carrier pullback comparison is already proved invertible. -/
def algebraAdjointIsoOfModuleComparison {Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} (qc : IsQuasiCoherentSheafAlgebra A) {B : Under Y.sheaf}
    (e : (Scheme.Modules.pullback f).obj (algebraUnderlyingModule A) ≅ algebraUnderlyingModule B)
    (g : A ⟶ (pushforwardAlgebra f).obj B)
    (recovers : algebraUnderlyingDirectImageMap f g =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom) :
    (pullbackAlgebra f).obj A ≅ B := by
  let s := ((pullbackAlgebraAdjunction f).homEquiv A B).symm g
  have h : pullbackAlgebraUnderlyingMap f A ≫ (algebraUnderlyingFunctor Y).map s = e.hom := by
    rw [algebraAdjoint_underlying, recovers, Equiv.symm_apply_apply]
  haveI := pullbackAlgebraUnderlyingMap_isIso f qc
  haveI : IsIso (pullbackAlgebraUnderlyingMap f A ≫ (algebraUnderlyingFunctor Y).map s) := by
    rw [h]
    infer_instance
  haveI : IsIso ((algebraUnderlyingFunctor Y).map s) :=
    IsIso.of_isIso_comp_left (pullbackAlgebraUnderlyingMap f A) _
  haveI : IsIso s := isIso_of_reflects_iso s (algebraUnderlyingFunctor Y)
  exact asIso s

/-- The forward map of the algebra isomorphism is the actual adjoint
of the given direct-image comparison. -/
@[simp] theorem algebraAdjointIsoOfModuleComparison_hom {Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} (qc : IsQuasiCoherentSheafAlgebra A) {B : Under Y.sheaf}
    (e : (Scheme.Modules.pullback f).obj (algebraUnderlyingModule A) ≅ algebraUnderlyingModule B)
    (g : A ⟶ (pushforwardAlgebra f).obj B)
    (recovers : algebraUnderlyingDirectImageMap f g =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom) :
    (algebraAdjointIsoOfModuleComparison f qc e g recovers).hom =
      ((pullbackAlgebraAdjunction f).homEquiv A B).symm g := rfl

/-- The effective algebra-descent counit on each original cover
component is an isomorphism of the actual algebra sheaves. -/
def algebraDescendedLocalIso (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) (i : cover.I₀) :
    (pullbackAlgebra (cover.f i)).obj (algebraDescendedObject cover D).obj ≅ (D.obj i).obj :=
  algebraAdjointIsoOfModuleComparison (cover.f i) (algebraDescendedObject cover D).property
    ((Scheme.Modules.pullback (cover.f i)).mapIso (algebraDescendedModuleIso cover D) ≪≫
      algebraDescendedCarrierIso cover D i)
    (algebraDescendedLocalMap cover D i)
    (by
      change (algebraUnderlyingFunctor X).map (algebraDescendedLocalMap cover D i) =
        (Scheme.Modules.pullbackPushforwardAdjunction (cover.f i)).homEquiv _ _
          ((Scheme.Modules.pullback (cover.f i)).map (algebraDescendedModuleIso cover D).hom ≫
            (algebraDescendedCarrierIso cover D i).hom)
      rw [Adjunction.homEquiv_naturality_left]
      exact algebraDescendedLocalMap_recovers cover D i)

/-- The overlap squares of a carrier-datum morphism imply the algebra overlap squares when its
 components are the given underlying algebra maps. -/
private theorem algebraDescent_comm_of_moduleMap (cover : FppfCover.{u,v} X)
    {D E : FppfAlgebraDescentData cover} (g : ∀ i, D.obj i ⟶ E.obj i)
    (m : algebraCarrierDescentData cover D ⟶ algebraCarrierDescentData cover E)
    (component : ∀ i, (m.hom i).hom = (algebraUnderlyingFunctor (cover.X i)).map (g i).hom)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (quasiCoherentSheafAlgebrasPseudofunctor.map p.op.toLoc).toFunctor.map (g i) ≫
        E.hom q p r hp hr =
      D.hom q p r hp hr ≫
        (quasiCoherentSheafAlgebrasPseudofunctor.map r.op.toLoc).toFunctor.map (g j) := by
  have moduleComm := algebraModuleDescent_raw_comm cover m q p r hp hr
  rw [component i, component j] at moduleComm
  change (Scheme.Modules.pullback p).map ((algebraUnderlyingFunctor (cover.X i)).map (g i).hom) ≫
      algebraDescentTransition cover E q p r hp hr =
    algebraDescentTransition cover D q p r hp hr ≫
      (Scheme.Modules.pullback r).map ((algebraUnderlyingFunctor (cover.X j)).map (g j).hom) at moduleComm
  rw [algebraDescentTransition_eq, algebraDescentTransition_eq] at moduleComm
  apply (quasiCoherentAlgebraUnderlyingFunctor Y).map_injective
  apply ObjectProperty.hom_ext
  change (algebraUnderlyingFunctor Y).map ((pullbackAlgebra p).map (g i).hom) ≫
      (algebraUnderlyingFunctor Y).map (E.hom q p r hp hr).hom =
    (algebraUnderlyingFunctor Y).map (D.hom q p r hp hr).hom ≫
      (algebraUnderlyingFunctor Y).map ((pullbackAlgebra r).map (g j).hom)
  let kp := pullbackAlgebraUnderlyingModuleIso p (D.obj i).obj (D.obj i).property
  let krD := pullbackAlgebraUnderlyingModuleIso r (D.obj j).obj (D.obj j).property
  let krE := pullbackAlgebraUnderlyingModuleIso r (E.obj j).obj (E.obj j).property
  have inverseNat : (algebraUnderlyingFunctor Y).map ((pullbackAlgebra r).map (g j).hom) ≫ krE.inv =
      krD.inv ≫ (Scheme.Modules.pullback r).map
        ((algebraUnderlyingFunctor (cover.X j)).map (g j).hom) :=
    (inverse_comparison_square krD krE
      ((Scheme.Modules.pullback r).map ((algebraUnderlyingFunctor (cover.X j)).map (g j).hom))
      ((algebraUnderlyingFunctor Y).map ((pullbackAlgebra r).map (g j).hom))
      (pullbackAlgebraUnderlyingMap_naturality r (g j).hom).symm).symm
  apply (cancel_epi kp.hom).1
  apply (cancel_mono krE.inv).1
  simp only [← Category.assoc]
  change ((pullbackAlgebraUnderlyingMap p (D.obj i).obj ≫
      (algebraUnderlyingFunctor Y).map ((pullbackAlgebra p).map (g i).hom)) ≫
      (algebraUnderlyingFunctor Y).map (E.hom q p r hp hr).hom) ≫ krE.inv = _
  rw [← pullbackAlgebraUnderlyingMap_naturality p (g i).hom]
  simp only [Category.assoc]
  rw [inverseNat]
  exact moduleComm

/-- Actual local algebra maps whose carrier maps form a module
descent morphism also form an ordinary algebra descent morphism. This
reflects the overlap square through the canonical carrier comparisons. -/
def algebraDescentHomOfModuleMap (cover : FppfCover.{u,v} X)
    {D E : FppfAlgebraDescentData cover} (g : ∀ i, D.obj i ⟶ E.obj i)
    (m : algebraCarrierDescentData cover D ⟶ algebraCarrierDescentData cover E)
    (component : ∀ i, (m.hom i).hom = (algebraUnderlyingFunctor (cover.X i)).map (g i).hom) : D ⟶ E where
  hom := g
  comm _ q _ _ p r hp hr := algebraDescent_comm_of_moduleMap cover g m component q p r hp hr

/-- The underlying map of an algebra-adjoint comparison is the
module comparison transported through the canonical carrier isomorphism. -/
theorem algebraAdjointIsoOfModuleComparison_underlying {Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} (qc : IsQuasiCoherentSheafAlgebra A) {B : Under Y.sheaf}
    (e : (Scheme.Modules.pullback f).obj (algebraUnderlyingModule A) ≅ algebraUnderlyingModule B)
    (g : A ⟶ (pushforwardAlgebra f).obj B)
    (recovers : algebraUnderlyingDirectImageMap f g =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom) :
    (algebraUnderlyingFunctor Y).map (algebraAdjointIsoOfModuleComparison f qc e g recovers).hom =
      (pullbackAlgebraUnderlyingModuleIso f A qc).inv ≫ e.hom := by
  apply (cancel_epi (pullbackAlgebraUnderlyingModuleIso f A qc).hom).1
  rw [Iso.hom_inv_id_assoc, algebraAdjointIsoOfModuleComparison_hom,
    pullbackAlgebraUnderlyingModuleIso_hom, algebraAdjoint_underlying, recovers,
    Equiv.symm_apply_apply]

/-- Combine the carrier comparison for restriction, the global carrier identification, and the
 module-descent counit into the local carrier recovery map. -/
private def algebraDescendedModuleComparisonMap (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    algebraCarrierDescentData cover ((fppfAlgebraComparison cover).obj (algebraDescendedObject cover D)) ⟶
      algebraCarrierDescentData cover D :=
  ((strongTransToDescentDataIso algebraCarrierStrongTrans cover.f).app (algebraDescendedObject cover D)).hom ≫
    (fppfModuleComparison cover).map (ObjectProperty.homMk (algebraDescendedModuleIso cover D).hom) ≫
      (algebraCarrierComparisonIso cover D).hom

/-- Each component of the carrier recovery map is the underlying module map of the reconstructed
 local algebra isomorphism. -/
private theorem algebraDescendedModuleComparisonMap_component (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) (i : cover.I₀) :
    ((algebraDescendedModuleComparisonMap cover D).hom i).hom =
      (algebraUnderlyingFunctor (cover.X i)).map (algebraDescendedLocalIso cover D i).hom := by
  rw [algebraDescendedLocalIso, algebraAdjointIsoOfModuleComparison_underlying]
  rfl

/-- Compatible local algebra isomorphisms form an isomorphism of descent data when their carrier
 maps have the supplied module descent squares. -/
private def algebraDescentIsoOfModuleMap (cover : FppfCover.{u,v} X)
    {D E : FppfAlgebraDescentData cover} (e : ∀ i, D.obj i ≅ E.obj i)
    (m : algebraCarrierDescentData cover D ⟶ algebraCarrierDescentData cover E)
    (component : ∀ i, (m.hom i).hom = (algebraUnderlyingFunctor (cover.X i)).map (e i).hom.hom) :
    D ≅ E :=
  Pseudofunctor.DescentData.isoMk e
    (fun _ q _ _ p r hp hr => algebraDescent_comm_of_moduleMap cover
      (fun i => (e i).hom) m component q p r hp hr)

/-- Effective descent of actual quasi-coherent algebras on an ordinary
fppf covering datum: the constructed global algebra restricts to the
original local algebras with all original overlap algebra maps. -/
def algebraDescendedComparisonIso (cover : FppfCover.{u,v} X)
    (D : FppfAlgebraDescentData cover) :
    (fppfAlgebraComparison cover).obj (algebraDescendedObject cover D) ≅ D :=
  algebraDescentIsoOfModuleMap cover
    (fun i => ObjectProperty.isoMk _ (algebraDescendedLocalIso cover D i))
    (algebraDescendedModuleComparisonMap cover D)
    (algebraDescendedModuleComparisonMap_component cover D)

/-- Every ordinary local quasi-coherent algebra descent datum on an
fppf covering family is effectively induced by the constructed global
actual algebra. No global test-algebra family is supplied as input. -/
theorem fppfAlgebraComparison_essSurj (cover : FppfCover.{u,v} X) :
    (fppfAlgebraComparison cover).EssSurj where
  mem_essImage D := ⟨algebraDescendedObject cover D, ⟨algebraDescendedComparisonIso cover D⟩⟩

/-- A comparison of functors transports the image of a morphism between two restrictions. -/
private def mapBetweenRestrictions {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (H : D ⥤ E) {K : C ⥤ E} (e : F ⋙ H ≅ K)
    {A B : C} (m : F.obj A ⟶ F.obj B) : K.obj A ⟶ K.obj B :=
  (e.app A).inv ≫ H.map m ≫ (e.app B).hom

/-- A morphism between restrictions of global algebras induces a module-datum morphism through the
 natural carrier comparisons. -/
private def algebraCanonicalCarrierMap (cover : FppfCover.{u,v} X)
    {A B : quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X))}
    (m : (fppfAlgebraComparison cover).obj A ⟶ (fppfAlgebraComparison cover).obj B) :
    (fppfModuleComparison cover).obj ((quasiCoherentAlgebraUnderlyingFunctor X).obj A) ⟶
      (fppfModuleComparison cover).obj ((quasiCoherentAlgebraUnderlyingFunctor X).obj B) :=
  mapBetweenRestrictions (fppfAlgebraComparison cover)
    (strongTransDescentFunctor algebraCarrierStrongTrans cover.f)
    (K := quasiCoherentAlgebraUnderlyingFunctor X ⋙ fppfModuleComparison cover)
    (strongTransToDescentDataIso algebraCarrierStrongTrans cover.f) (A := A) (B := B) m

/-- The carrier-datum component is the given local algebra map conjugated by the two canonical
 underlying-module pullback comparisons. -/
private theorem algebraCanonicalCarrierMap_component (cover : FppfCover.{u,v} X)
    {A B : quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X))}
    (m : (fppfAlgebraComparison cover).obj A ⟶ (fppfAlgebraComparison cover).obj B) (i : cover.I₀) :
    ((algebraCanonicalCarrierMap cover m).hom i).hom =
      (pullbackAlgebraUnderlyingModuleIso (cover.f i) A.obj A.property).hom ≫
        (algebraUnderlyingFunctor (cover.X i)).map (m.hom i).hom ≫
        (pullbackAlgebraUnderlyingModuleIso (cover.f i) B.obj B.property).inv := rfl

/-- The local algebra map between pullbacks is expressed by its adjoint into the direct image of the
 target pullback. -/
private def algebraCanonicalSource (cover : FppfCover.{u,v} X)
    {A B : quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X))}
    (m : (fppfAlgebraComparison cover).obj A ⟶ (fppfAlgebraComparison cover).obj B) (i : cover.I₀) :
    A.obj ⟶ (pushforwardAlgebra (cover.f i)).obj ((pullbackAlgebra (cover.f i)).obj B.obj) :=
  (pullbackAlgebraAdjunction (cover.f i)).homEquiv A.obj _ (m.hom i).hom

/-- The carrier-datum component is the module adjoint of the same local algebra map, expressed
 through the target carrier comparison. -/
private theorem algebraCanonicalCarrierMap_as_local (cover : FppfCover.{u,v} X)
    {A B : quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X))}
    (m : (fppfAlgebraComparison cover).obj A ⟶ (fppfAlgebraComparison cover).obj B) (i : cover.I₀) :
    ((algebraCanonicalCarrierMap cover m).hom i).hom =
      localAlgebraMapAsModule (cover.f i)
        (pullbackAlgebraUnderlyingModuleIso (cover.f i) B.obj B.property)
        (algebraCanonicalSource cover m i) := by
  rw [algebraCanonicalCarrierMap_component]
  have h := algebraAdjoint_underlying (cover.f i) (algebraCanonicalSource cover m i)
  change pullbackAlgebraUnderlyingMap (cover.f i) A.obj ≫
      (algebraUnderlyingFunctor (cover.X i)).map
        (((pullbackAlgebraAdjunction (cover.f i)).homEquiv A.obj _).symm
          (((pullbackAlgebraAdjunction (cover.f i)).homEquiv A.obj _) (m.hom i).hom)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  change (pullbackAlgebraUnderlyingMap (cover.f i) A.obj ≫
      (algebraUnderlyingFunctor (cover.X i)).map (m.hom i).hom) ≫
      (pullbackAlgebraUnderlyingModuleIso (cover.f i) B.obj B.property).inv = _
  exact congrArg (fun k => k ≫ (pullbackAlgebraUnderlyingModuleIso (cover.f i) B.obj B.property).inv) h

/-- Effective module descent lifts the compatible carrier-datum morphism to a map between the
 original global underlying modules. -/
private def algebraCanonicalCarrierPreimage (cover : FppfCover.{u,v} X)
    {A B : quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X))}
    (m : (fppfAlgebraComparison cover).obj A ⟶ (fppfAlgebraComparison cover).obj B) :
    algebraUnderlyingModule A.obj ⟶ algebraUnderlyingModule B.obj := by
  letI := fppfModuleComparison_isEquivalence cover
  exact ((fppfModuleComparison cover).preimage (algebraCanonicalCarrierMap cover m)).hom

/-- Pulling back the lifted global module map recovers every component of the original carrier-datum
 morphism. -/
private theorem algebraCanonicalCarrierPreimage_recovers (cover : FppfCover.{u,v} X)
    {A B : quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X))}
    (m : (fppfAlgebraComparison cover).obj A ⟶ (fppfAlgebraComparison cover).obj B) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).map (algebraCanonicalCarrierPreimage cover m) =
      ((algebraCanonicalCarrierMap cover m).hom i).hom := by
  letI := fppfModuleComparison_isEquivalence cover
  exact congrArg (fun k => (k.hom i).hom)
    ((fppfModuleComparison cover).map_preimage (algebraCanonicalCarrierMap cover m))

/-- Forgetting an algebra map into a direct image preserves its map on sections. -/
private theorem algebraUnderlyingFunctor_map_directImage {Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {C : Under Y.sheaf} (g : A ⟶ (pushforwardAlgebra f).obj C) :
    (algebraUnderlyingFunctor X).map g = algebraUnderlyingDirectImageMap f g := rfl

/-- Forgetting the algebra adjunction unit gives the module unit followed by the canonical
 underlying-module pullback comparison. -/
private theorem algebraAdjunctionUnit_recovers {Y : Scheme.{u}} (f : Y ⟶ X)
    (B : Under X.sheaf) (qc : IsQuasiCoherentSheafAlgebra B) :
    (algebraUnderlyingFunctor X).map ((pullbackAlgebraAdjunction f).unit.app B) =
      localAlgebraModuleMap f (pullbackAlgebraUnderlyingModuleIso f B qc) := by
  rw [algebraUnderlyingFunctor_map_directImage f, localAlgebraModuleMap,
    pullbackAlgebraUnderlyingModuleIso_hom, pullbackAlgebraUnderlyingMap_moduleUnit]

/-- The adjoint of a pulled-back global algebra map is that map followed by the algebra adjunction
 unit. -/
private theorem algebraAdjunction_map_homEquiv {Y : Scheme.{u}} (f : Y ⟶ X)
    {A B : Under X.sheaf} (g : A ⟶ B) :
    (pullbackAlgebraAdjunction f).homEquiv A ((pullbackAlgebra f).obj B)
      ((pullbackAlgebra f).map g) = g ≫ (pullbackAlgebraAdjunction f).unit.app B := by
  simpa only [Category.comp_id, Adjunction.homEquiv_id] using
    (Adjunction.homEquiv_naturality_left (pullbackAlgebraAdjunction f) g (𝟙 ((pullbackAlgebra f).obj B)))

/-- A compatible morphism between restrictions of global algebras comes from a global algebra map,
 reconstructed from its descended carrier map. -/
private theorem algebraCanonicalMap_exists (cover : FppfCover.{u,v} X)
    {A B : quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X))}
    (m : (fppfAlgebraComparison cover).obj A ⟶ (fppfAlgebraComparison cover).obj B) :
    ∃ f : A ⟶ B, (fppfAlgebraComparison cover).map f = m := by
  obtain ⟨f, _, recovers⟩ := exists_algebraHom_of_fppf_module_map cover B.property
    (fun i => (pullbackAlgebra (cover.f i)).obj B.obj)
    (fun i => pullbackAlgebraUnderlyingModuleIso (cover.f i) B.obj B.property)
    (fun i => (pullbackAlgebraAdjunction (cover.f i)).unit.app B.obj)
    (fun i => algebraAdjunctionUnit_recovers (cover.f i) B.obj B.property)
    (algebraCanonicalSource cover m) (algebraCanonicalCarrierPreimage cover m)
    (fun i => localAlgebraMapAsModule_recovers (cover.f i)
      (pullbackAlgebraUnderlyingModuleIso (cover.f i) B.obj B.property)
      (algebraCanonicalSource cover m i) (algebraCanonicalCarrierPreimage cover m)
      ((algebraCanonicalCarrierPreimage_recovers cover m i).trans (algebraCanonicalCarrierMap_as_local cover m i)))
  refine ⟨ObjectProperty.homMk f, ?_⟩
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  apply ObjectProperty.hom_ext
  apply ((pullbackAlgebraAdjunction (cover.f i)).homEquiv A.obj _).injective
  change (pullbackAlgebraAdjunction (cover.f i)).homEquiv A.obj _ ((pullbackAlgebra (cover.f i)).map f) = _
  rw [algebraAdjunction_map_homEquiv]
  exact recovers i

/-- Compatible local algebra maps descend to global algebra maps, furnishing fullness of the algebra
 comparison. -/
private theorem algebraComparison_full (cover : FppfCover.{u,v} X) :
    (fppfAlgebraComparison cover).Full where
  map_surjective m := algebraCanonicalMap_exists cover m

/-- The faithful module comparison and carrier forgetful functor detect equality of global algebra
 maps from their restrictions. -/
private theorem algebraComparison_faithful (cover : FppfCover.{u,v} X) :
    (fppfAlgebraComparison cover).Faithful := by
  letI := fppfModuleComparison_isEquivalence cover
  letI : ((algebraCarrierStrongTrans.app (.mk (op X))).toFunctor).Faithful :=
    quasiCoherentAlgebraUnderlyingFunctor_faithful X
  exact Functor.Faithful.of_comp_iso (strongTransToDescentDataIso algebraCarrierStrongTrans cover.f)

/-- All actual algebra morphisms descend uniquely through the same
fppf comparison. Multiplication and unit preservation are proved by
reflection of the original local algebra maps. -/
def fppfAlgebraComparison_fullyFaithful (cover : FppfCover.{u,v} X) :
    (fppfAlgebraComparison cover).FullyFaithful := by
  letI := algebraComparison_full cover
  letI := algebraComparison_faithful cover
  exact Functor.FullyFaithful.ofFullyFaithful (fppfAlgebraComparison cover)

/-- Effective fppf descent of actual quasi-coherent algebra sheaves,
including every algebra morphism, over the original covering family.
The input datum has only local algebras and their overlap comparisons. -/
theorem fppfAlgebraComparison_isEquivalence (cover : FppfCover.{u,v} X) :
    (fppfAlgebraComparison cover).IsEquivalence := by
  letI := algebraComparison_full cover
  letI := algebraComparison_faithful cover
  letI := fppfAlgebraComparison_essSurj cover
  exact { }

/-- The actual equivalence between global quasi-coherent algebra
sheaves and ordinary algebra descent data on an fppf covering family. -/
def fppfAlgebraEquivalence (cover : FppfCover.{u,v} X) :
    quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op X)) ≌ FppfAlgebraDescentData cover := by
  letI := fppfAlgebraComparison_isEquivalence cover
  exact (fppfAlgebraComparison cover).asEquivalence

/-- Actual quasi-coherent algebra sheaves and all their algebra maps
form an fppf stack on the full scheme category, by the proved ordinary
algebra effective descent comparisons. -/
theorem quasiCoherentSheafAlgebras_isFppfStack :
    quasiCoherentSheafAlgebrasPseudofunctor.{u}.IsStack fppfTopology := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun X => inferInstanceAs (LocallyOfFinitePresentation (𝟙 X)) }
  apply Pseudofunctor.IsStack.of_precoverage (J := Scheme.precoverage FppfComponent)
  intro X R hR
  let cover : FppfCover.{u,u+1} X := ⟨R.preZeroHypercover, R.presieve₀_preZeroHypercover.symm ▸ hR⟩
  have eq : cover.presieve₀ = R := R.presieve₀_preZeroHypercover
  rw [← eq]
  exact (quasiCoherentSheafAlgebrasPseudofunctor.isStackFor_ofArrows_iff cover.f).2
    (fppfAlgebraComparison_isEquivalence cover)

end

end SHIGURE.SchemeDescent
