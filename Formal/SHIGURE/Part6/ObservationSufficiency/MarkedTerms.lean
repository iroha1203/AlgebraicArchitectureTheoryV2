import Formal.SHIGURE.Part6.ObservationSufficiency.CoefficientChange
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Subfunctor.Basic

/-! # Marks for finite tuples without a natural input

Section 20.1 with multiple inputs. Under a structure map, each variable
in a context is sent along the map on its own sort.

## Implementation notes

A signature need not contain a sort for the product of its input sorts.
The Part I assignment type gives this product, including empty contexts.
A subfunctor of these assignments describes the permitted tuples. The
inequality of subfunctors below is exactly inclusion in the term domain.
It asks for neither a tuple fixed by all symmetries nor a choice of one.
-/

open CategoryTheory
universe u v w
namespace SHIGURE.Query

variable {σ : Signature.{u}} {U : Type v} [Category.{w} U]
  (A : U ⥤ Structure σ) {Γ : List σ.SortType} {t : σ.SortType}

/-- Families of finite dependent tuples of states. -/
@[simps]
def tuples (Γ : List σ.SortType) : U ⥤ Type u where
  obj i := Assignment (A.obj i).carrier Γ
  map f := Assignment.map (show StructureMap _ _ from A.map f).onSort
  map_id i := by rw [A.map_id]; rfl
  map_comp f g := by rw [A.map_comp]; rfl

/-- The actual domain of a selected quantity, stable by Theorem 1.8(2). -/
@[simps]
def termDomain (p : Term σ Γ t) : Subfunctor (tuples A Γ) where
  obj i := p.domain (A.obj i)
  map f _ hx := (show StructureMap _ _ from A.map f).mem_domain_map p _ hx

/-- Evaluation on the entire domain before restricting to the allowed marks. -/
noncomputable def termEvaluation (p : Term σ Γ t) :
    (termDomain A p).toFunctor ⟶ states A t where
  app i x := (p.eval (A.obj i) x.val).get ((p.mem_domain_iff _ _).mp x.property)
  naturality i j f := by
    funext x
    exact ((show StructureMap _ _ from A.map f).eval_get_map p x.val x.property).symm

/-- Characterization of the transported value by the original graph. -/
theorem termEvaluation_mem (p : Term σ Γ t) (i : U) (x : (termDomain A p).toFunctor.obj i) :
    (termEvaluation A p).app i x ∈ p.eval (A.obj i) x.val := ⟨_, rfl⟩

variable {A} (p : Term σ Γ t) {M : Subfunctor (tuples A Γ)}
  (inside : M ≤ termDomain A p) {O : U ⥤ Type u} (r : states A t ⟶ O)

/-- Apply the multi-input term and read the result at the given mark. -/
noncomputable def markedTerm : M.toFunctor ⟶ O :=
  Subfunctor.homOfLe inside ≫ termEvaluation A p ≫ r

/-- The natural transformation uses precisely the result of evaluating
the term at the indicated tuple. -/
theorem markedTerm_apply (i : U) (x : M.toFunctor.obj i) :
    (markedTerm p inside r).app i x =
      r.app i ((p.eval (A.obj i) x.val).get ((p.mem_domain_iff _ _).mp
        (inside i x.property))) := rfl

/-- Restrict the marked reading to an arrow carrying one mark to the
other. For fixed value sorts this states invariance in the pointed family. -/
theorem markedTerm_map {x y : M.toFunctor.Elements} (f : x ⟶ y) :
    O.map f.val ((markedTerm p inside r).app x.1 x.2) =
      (markedTerm p inside r).app y.1 y.2 :=
  (FunctorToTypes.naturality _ _ (markedTerm p inside r) f.val x.2).symm.trans
    (congrArg ((markedTerm p inside r).app y.1) f.property)

/-- The marked observation as a functor on the family of permitted tuples,
including objects over which no natural input can be selected. -/
noncomputable def pointedTerm {Z : Type u} (o : states A t ⟶ (Functor.const U).obj Z) :
    M.toFunctor.Elements ⥤ Discrete Z where
  obj x := ⟨(markedTerm p inside o).app x.1 x.2⟩
  map f := Discrete.eqToHom' (markedTerm_map p inside o f)

/-- The multi-input case of forgetting a mark, with changing values. -/
noncomputable def forgetTuple (inh : ∀ i, Nonempty (M.obj i))
    (same : ∀ i x y, (markedTerm p inside r).app i x = (markedTerm p inside r).app i y) :
    O.sections :=
  descendMoving (markedTerm p inside r) inh same

/-- Forgetting commutes with evaluation at every actual allowed tuple. -/
theorem forgetTuple_apply (inh same) (i : U) (x : M.toFunctor.obj i) :
    (forgetTuple p inside r inh same).val i = (markedTerm p inside r).app i x :=
  (descendMoving_apply _ inh same i x).symm

end SHIGURE.Query
