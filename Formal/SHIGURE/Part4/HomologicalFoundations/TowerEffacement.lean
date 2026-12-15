import Formal.SHIGURE.Part4.HomologicalFoundations.TowerSequence
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerEmbedding

/-!
# Functorial effacement by initial products (C.4)

Implementation notes. For an arbitrary stagewise injection A → B we will use
A → J(B) as well as A → J(A). Both middle terms have vanishing first derived
limit. This permits comparison of connecting maps without choosing a splitting
or assuming the existence of an injective object at any stage.
-/

noncomputable section
namespace SHIGURE.CountableTower.Tower

open CategoryTheory
universe u v
variable {R : Type u} [CommRing R] {A B C : Tower.{u,v} R}

/-- C.4, the auxiliary tower of products of all stages through n. -/
def envelope (A : Tower.{u,v} R) : Tower.{u,v} R where
  obj n := ModuleCat.of R (InitialProduct (fun i => A.obj i) n)
  step := initialProjection (M := fun i => A.obj i)

/-- C.4, the embedding as a morphism of towers. -/
def includeEnvelope (A : Tower.{u,v} R) : A ⟶ envelope A where
  app := initialEmbedding (M := fun i => A.obj i) A.step
  comm n x := (DFunLike.congr_fun (initialEmbedding_natural
    (M := fun i => A.obj i) A.step n) x).symm

/-- C.4, the inclusion is injective on the entire input module at each stage. -/
theorem includeEnvelope_injective (A : Tower.{u,v} R) (n : ℕ) :
    Function.Injective ((includeEnvelope A).app n) :=
  initialEmbedding_injective (M := fun i => A.obj i) A.step n

/-- C.4, the middle term kills the first derived limit. -/
theorem envelope_vanishes (A : Tower.{u,v} R) : Subsingleton (envelope A).L1 :=
  initialProjection_limOne_subsingleton (R := R) (M := fun i => A.obj i)

/-- A map of towers acts on every coordinate of the auxiliary products. -/
def envelopeMap (f : A ⟶ B) : envelope A ⟶ envelope B where
  app _ := {
    toFun := fun x i => f.app i.val (x i)
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  comm _ _ := rfl

/-- The C.4 embedding is natural for maps of towers. -/
theorem includeEnvelope_natural (f : A ⟶ B) :
    includeEnvelope A ≫ envelopeMap f = f ≫ includeEnvelope B := by
  have h (i n : ℕ) (e : i ≤ n) (x : A.obj n) :
      f.app i (transition (M := fun i => A.obj i) A.step i e x) =
      transition (M := fun i => B.obj i) B.step i e (f.app n x) := by
    induction e with
    | refl => simp
    | step e ih =>
      rw [transition_succ _ e, transition_succ _ e, LinearMap.comp_apply, ih,
        f.comm, LinearMap.comp_apply]
  apply Hom.ext
  funext n
  apply LinearMap.ext
  intro x
  exact funext fun i => h i.val n (Nat.le_of_lt_succ i.isLt) x

end SHIGURE.CountableTower.Tower
