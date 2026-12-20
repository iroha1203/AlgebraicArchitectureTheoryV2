import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Records

/-! # The two naturality conditions for the evaluation of a change

## Implementation notes

Construction 20.5 distinguishes invariance under a comparison fixing the input
from (20.2a), which moves the input. They are kept as separate conditions on
the primitive value, before forming any family of solutions. Discreteness gives
the higher compatibility of the resulting evaluation map. Taking the allowed
values to be a mathlib subfunctor then permits the second pullback of Chapter 8.
-/

universe b h v u w m k

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory SHIGURE.ConstrainedChanges

variable {U : Type b} [Category.{h} U]

/-- The set-valued input and primitive evaluation hypotheses in Construction 20.5.
The choice of an endpoint identification is part of the argument of `read`. -/
structure Evaluation (R : Records.{b,h,v,u,w,m} U) where
  /-- The functor E of possible values. -/
  values : U ⥤ Type k
  /-- The specified subfunctor V of permitted values. -/
  allowed : Subfunctor values
  /-- The primitive value at a marked record, before imposing membership in V. -/
  read (a : U) (c : R.changes.obj ⟨a⟩) :
    ((R.endpoint.app a).obj c ≅ R.input a) → values.obj a
  /-- Invariance for the endpoint comparisons of Construction 8.8 at fixed input. -/
  invariant (a : U) {c d : R.changes.obj ⟨a⟩} (γ : c ⟶ d)
    (α : (R.endpoint.app a).obj c ≅ R.input a)
    (α' : (R.endpoint.app a).obj d ≅ R.input a) :
    (R.endpoint.app a).map γ ≫ α'.hom = α.hom → read a c α = read a d α'
  /-- Equation (20.2a) including the prescribed rule and coefficient transports. -/
  natural {a b : U} (τ : a ⟶ b) (c : R.changes.obj ⟨a⟩)
    (α : (R.endpoint.app a).obj c ≅ R.input a) :
    read b ((R.changes.map τ.toLoc).toFunctor.obj c) (R.carryIso τ c α) =
      values.map τ (read a c α)

namespace Evaluation

variable {R : Records.{b,h,v,u,w,m} U} (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- Construction 20.5, the subfunctor condition becomes equality of the
image with the target allowed set along any input isomorphism. -/
theorem image_allowed {a b : U} (τ : a ⟶ b) [IsIso τ] :
    A.values.map τ '' A.allowed.obj a = A.allowed.obj b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨e, he, rfl⟩
    exact A.allowed.map τ he
  · intro e he
    refine ⟨A.values.map (inv τ) e, A.allowed.map (inv τ) he, ?_⟩
    rw [← FunctorToTypes.map_comp_apply, IsIso.inv_hom_id, FunctorToTypes.map_id_apply]

/-- The first of the two primitive hypotheses gives the actual functor to
the discrete evaluation groupoid at each fixed input. -/
@[simps! obj_as]
def atPoint (a : U) : R.Marked a ⥤ Discrete (A.values.obj a) where
  obj x := ⟨A.read a x.fst x.iso⟩
  map {x y} f := eqToHom (congrArg Discrete.mk
    (A.invariant a f.fst x.iso y.iso (endpointFiber_hom_condition _ _ f)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Arrow equality in the value groupoid, with the target type given explicitly
when it appears as an object of the pseudofunctor `discreteValueFamily`. -/
private theorem discrete_ext {T : Type k} {x y : Discrete T} (f g : x ⟶ y) :
    f = g := Subsingleton.elim _ _

/-- Equation (20.2a) produces the naturality isomorphism on marked records.
Both coherence diagrams are then equalities in a discrete category. -/
def comparison :
    FamilyComparison R.markedFamily (discreteValueFamily A.values) where
  app := A.atPoint
  naturality {a b} τ := NatIso.ofComponents (fun x => eqToIso (Discrete.ext
    (A.natural τ x.fst x.iso))) (by intros; apply discrete_ext (T := A.values.obj b))
  unit a _ := discrete_ext (T := A.values.obj a) _ _
  composition {a b c} _ _ _ := discrete_ext (T := A.values.obj c) _ _

/-- Construction 20.5, apply the two pullbacks of Construction 8.8 to
the transported inputs. This builds solution transport, its two unit laws
and its associativity coherence from the primitive data. -/
def family : Pseudofunctor (LocallyDiscrete U) Cat.{max v k, max u w k} :=
  conditionalChangeFamily R.changes R.models R.endpoint R.point
    A.values A.allowed A.comparison

/-- Every solution comparison over one input is invertible. This follows
from the two pullback constructions on the independent record groupoid. -/
instance fiberIsGroupoid (a : U) : IsGroupoid (A.family.obj ⟨a⟩) := by
  change IsGroupoid (CategoryTheory.Limits.CategoricalPullback (A.atPoint a)
    (Discrete.functor (fun x : A.allowed.obj a => Discrete.mk x.val)))
  infer_instance

/-- Constructor for the Chapter 8 solution at an input in (20.2).
Both the given element of V and its equality to the evaluation are retained. -/
def atInputObj (a : U) (c : R.changes.obj ⟨a⟩)
    (α : (R.endpoint.app a).obj c ≅ R.input a) (e : A.allowed.obj a)
    (he : A.read a c α = e.val) : A.family.obj ⟨a⟩ :=
  ⟨endpointFiberObj _ _ c α, ⟨e⟩, eqToIso (congrArg Discrete.mk he)⟩

/-- Destructor for the value equation of (20.2). -/
theorem value_eq {a : U} (x : A.family.obj ⟨a⟩) :
    A.read a x.fst.fst x.fst.iso = x.snd.as.val :=
  Discrete.eq_of_hom x.iso.hom

/-- At a given record and mark, the allowed value in (20.2) is unique. -/
theorem value_unique {a : U} (x y : A.family.obj ⟨a⟩) (h : x.fst = y.fst) :
    x.snd.as = y.snd.as :=
  conditionalChangeFamily_value_unique _ _ _ _ _ _ A.comparison a x y h

end Evaluation

end SHIGURE.SolutionFamily
