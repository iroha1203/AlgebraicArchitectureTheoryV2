import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisModelIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedNaturalModels

/-! # Basis changes preserving the original complete fixed reduct

Definition 2.2 fixes all sorts in the common subsignature. The literal named
reduct therefore remains equal, for every coefficient algebra and every
primitive, without an additional primitive stabilizer or Law certificate.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R]

namespace PolynomialBasisFamily

/-- A basis equal to the unit at a sort acts identically on its actual carriers. -/
theorem natural_app_eq_self {σ : Type u} {m : σ → ℕ}
    (G : PolynomialBasisFamily R m) (s : σ) (hs : G s = 1)
    (U : Type u) [CommRing U] [Algebra R U] (x : Fin (m s) → U) :
    G.natural.app U s x = x := by
  have hc : G.natural s = (1 : PolynomialBasisFamily R m).natural s := by
    change evaluateMatrix (fun i j : ULift.{u} (Fin (m s)) =>
        (G s : Matrix (Fin (m s)) (Fin (m s)) R) i.down j.down) =
      evaluateMatrix (fun i j : ULift.{u} (Fin (m s)) =>
        ((1 : Matrix.GeneralLinearGroup (Fin (m s)) R) :
          Matrix (Fin (m s)) (Fin (m s)) R) i.down j.down)
    rw [hs]
  have hn : G.natural s = (identityLinearStateFamily R m) s :=
    hc.trans (congrFun PolynomialBasisFamily.natural_one s)
  funext j
  exact congrFun (congrArg (fun H : NaturalLinearMap R
    (ULift.{u} (Fin (m s))) (ULift.{u} (Fin (m s))) =>
      H.app U (fun i => x i.down)) hn) ⟨j⟩

end PolynomialBasisFamily

variable {S T : Signature.{u}}
  [IsEmpty S.Rel] [IsEmpty S.Partial] [IsEmpty T.Rel] [IsEmpty T.Partial]
  {m : T.SortType → ℕ}

/-- The actual named reduct is unchanged when every selected sort has unit basis. -/
theorem NaturalStructure.changeBasis_actual_reduct (A : NaturalStructure R T m)
    (G : PolynomialBasisFamily R m) (names : SignatureNames S T)
    (hG : ∀ s, G (names.onSort s) = 1)
    (U : Type u) [CommRing U] [Algebra R U] :
    names.restrict ((A.changeBasis G).toStructure U) = names.restrict (A.toStructure U) := by
  let h := Copying.restrictNativeMap names (A.changeBasisInverse G U)
  have maps : h.onSort = fun _ => id := by
    funext s x
    exact G.natural_app_eq_self (names.onSort s) (hG s) U x
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext f xs
    have ht := h.total_comm f xs
    simpa only [maps, Assignment.map_id] using ht
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext q xs
    have hq := h.quantity_comm q xs
    simpa only [maps, Assignment.map_id] using hq

/-- The independent natural reduct retains all primitives at the selected sorts. -/
theorem NaturalStructure.changeBasis_restrict (A : NaturalStructure R T m)
    (G : PolynomialBasisFamily R m) (names : SignatureNames S T)
    (hG : ∀ s, G (names.onSort s) = 1) :
    (A.changeBasis G).restrict names = A.restrict names := by
  apply NaturalStructure.eq_of_toStructure_eq
  intro U inst alg
  rw [NaturalStructure.toStructure_restrict, NaturalStructure.toStructure_restrict]
  exact A.changeBasis_actual_reduct G names hG U

/-- Definition 2.2: unit bases on the whole subsignature preserve every fixed
polynomial coefficient, generated from equality of the original actual reduct. -/
theorem NaturalModel.changeBasis_fixedPolynomialReduct {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : T.signature.SortType → ℕ} {fixedRank : S.SortType → ℕ}
    (A : NaturalModel R T m) (G : PolynomialBasisFamily R m)
    (names : Subsignature S T.signature)
    (same : ∀ s, m (names.val.onSort s) = fixedRank s)
    (D : NaturalStructure R S fixedRank)
    (fixed : FixedPolynomialReduct names.val same A.val D)
    (hG : ∀ s, G (names.val.onSort s) = 1) :
    FixedPolynomialReduct names.val same (A.changeBasis G).val D := by
  apply (fixedPolynomialReduct_iff_natural names.val same _ D).2
  change ((A.val.changeBasis G).restrict names.val).changeRank (funext same) = D
  rw [A.val.changeBasis_restrict G names.val hG]
  exact (fixedPolynomialReduct_iff_natural names.val same A.val D).1 fixed

end SHIGURE.PolynomialRealizations
