import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawContextComposition
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChangeNerveCellTransport
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeUnits
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportInterchangeCoherence

/-! # 定理7.6–7.7 の通常 Tensor の文脈単位・合成と係数変更

元の各文脈比較と交換同型は関手等式に由来する。全経路の評価でその貼合せを比較し、
完全忠実性で元の経路へ戻す。係数単位・合成の比較には等式を仮定しない。 -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory TensorRealization NativeCopyingTotalCellReadout EvaluatedTransport

variable {C₀ C₁ C₂ C₃ : Type*} [Category* C₀] [Category* C₁] [Category* C₂] [Category* C₃]

/-- Theorem 7.7 restriction helper. A composite functor equality and the nerve compositor express
the comparison of nested restrictions as transport. -/
private theorem ctxComp {L : C₀ ⥤ C₁} {M : C₁ ⥤ C₂} {N : C₀ ⥤ C₂}
    (p : L ⋙ M = N) (n : ℕ) :
    isoHomTransport ((changeNerveMapComp L M n).symm ≪≫ changeNerveMapIso (eqToIso p) n) :=
  isoHomTransport_trans (isoHomTransport_symm (changeNerveMapComp_transport L M n))
    (changeNerveMapIso_transport (isoHomTransport_eqToIso p) n)

/-- Theorem 7.7 unit helper. Combine the equality for reflexive restriction with the nerve identity
comparison to normalize the evaluated path unit. -/
private theorem ctxId {L : C₀ ⥤ C₀} (p : L = 𝟭 _) (n : ℕ) :
    isoHomTransport (changeNerveMapIso (eqToIso p) n ≪≫ changeNerveMapId _ n) :=
  isoHomTransport_trans (changeNerveMapIso_transport (isoHomTransport_eqToIso p) n)
    (changeNerveMapId_transport _ n)

/-- Theorem 7.7 interchange helper. The commuting functor square of Setting 7.1 and both nerve
compositors determine the transport between the mixed routes. -/
private theorem ctxCross {L : C₀ ⥤ C₁} {M : C₁ ⥤ C₃} {N : C₀ ⥤ C₂} {P : C₂ ⥤ C₃}
    (p : L ⋙ M = N ⋙ P) (n : ℕ) :
    isoHomTransport ((changeNerveMapComp L M n).symm ≪≫ changeNerveMapIso (eqToIso p) n ≪≫
      changeNerveMapComp N P n) :=
  isoHomTransport_trans (isoHomTransport_symm (changeNerveMapComp_transport L M n))
    (isoHomTransport_trans (changeNerveMapIso_transport (isoHomTransport_eqToIso p) n)
      (changeNerveMapComp_transport N P n))

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  {U V W : ChosenContextFamily ident} (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (V.val i)) (V.val l))
  (treesW : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (W.val i)) (W.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K) (n : ℕ)

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "changed" => Functor.obj (fixedDataChange b) D
local notation "faithful[" X "," t "," Q "," d "]" =>
  Functor.FullyFaithful.ofFullyFaithful (Equivalence.functor (retainedRawPathsEquivalence ident names (@kept) X t Q d n))
local notation "coeff[" X "," t "]" => retainedRawCoefficientPaths ident names (@kept) X t R D b n
local notation "coeffEval[" X "," t "]" =>
  retainedRawCoefficientPaths_evaluation ident names (@kept) X t R D b n
local notation "res[" a "," t "," z "," Q "," d "]" =>
  retainedRawContextPaths ident names (@kept) a t z Q d n
local notation "resEval[" a "," t "," z "," Q "," d "]" =>
  retainedRawContextPaths_evaluation ident names (@kept) a t z Q d n
local notation "mixed[" a "," t "," z "]" =>
  retainedRawNestedCoefficientChi ident names (@kept) a t z R D b n
local notation "crossEq[" a "," t "," z "]" =>
  nestedContextCoefficientSquare ident a names (@kept) t z b D
local notation "cross[" a "," t "," z "]" =>
  (Iso.symm (changeNerveMapComp _ _ n) ≪≫ changeNerveMapIso (eqToIso (crossEq[a, t, z])) n ≪≫
    changeNerveMapComp _ _ n)
local notation "idEq[" Q "," d "]" => nestedContextRestriction_id ident names (@kept) (@treesU) Q d
local notation "idCell[" Q "," d "]" =>
  (changeNerveMapIso (eqToIso (idEq[Q, d])) n ≪≫ changeNerveMapId _ n)

/-- Theorem 7.7 tensor unit law. Under the supported identity inclusion, evaluation compares removal
of the restriction on either side of scalar extension. -/
theorem retainedRawNestedCoefficientChi_contextUnit :
    let L := coeff[U, (@treesU)]
    Functor.isoWhiskerRight (retainedRawContextIdentity ident names (@kept) (@treesU) R D n) L ≪≫
      Functor.leftUnitor L =
    mixed[le_refl U, (@treesU), (@treesU)] ≪≫
      (Functor.isoWhiskerLeft L (retainedRawContextIdentity ident names (@kept) (@treesU) S changed n) ≪≫
        Functor.rightUnitor L) := by
  apply lift_interchange_left_unit
    (faithful[U, (@treesU), R, D]) (faithful[U, (@treesU), S, changed])
    (coeffEval[U, (@treesU)])
    (resEval[le_refl U, (@treesU), (@treesU), S, changed])
    (resEval[le_refl U, (@treesU), (@treesU), R, D])
    (idCell[S, changed]) (idCell[R, D]) (cross[le_refl U, (@treesU), (@treesU)])
  exact isoHomTransport_unique
    (isoHomTransport_trans (isoHomTransport_whiskerRight (ctxId (idEq[R, D]) n) _)
      (isoHomTransport_leftUnitor _))
    (isoHomTransport_trans (ctxCross (crossEq[le_refl U, (@treesU), (@treesU)]) n)
      (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (ctxId (idEq[S, changed]) n))
        (isoHomTransport_rightUnitor _)))

variable (a : U ≤ V) (z : V ≤ W)
local notation "compEq[" Q "," d "]" =>
  nestedContextRestriction_comp ident names (@kept) (@treesU) (@treesV) (@treesW) Q d a z
local notation "compCell[" Q "," d "]" =>
  (Iso.symm (changeNerveMapComp _ _ n) ≪≫ changeNerveMapIso (eqToIso (compEq[Q, d])) n)
local notation "compPath[" Q "," d "]" =>
  retainedRawContextComposition ident names (@kept) (@treesU) (@treesV) (@treesW) Q d n a z

/-- Theorem 7.7 tensor pasting law. For two nested supported inclusions, path evaluation compares
direct interchange with the two squares pasted through the middle context. -/
theorem retainedRawNestedCoefficientChi_contextComposition :
    let firstR := res[z, (@treesV), (@treesW), R, D]
    let secondR := res[a, (@treesU), (@treesV), R, D]
    let firstS := res[z, (@treesV), (@treesW), S, changed]
    let secondS := res[a, (@treesU), (@treesV), S, changed]
    let small := coeff[U, (@treesU)]
    let middle := coeff[V, (@treesV)]
    let large := coeff[W, (@treesW)]
    (Functor.isoWhiskerRight (compPath[R, D]) small ≪≫ mixed[a.trans z, (@treesU), (@treesW)]) =
      (Functor.associator firstR secondR small ≪≫
        (Functor.isoWhiskerLeft firstR (mixed[a, (@treesU), (@treesV)]) ≪≫
          ((Functor.associator firstR middle secondS).symm ≪≫
            (Functor.isoWhiskerRight (mixed[z, (@treesV), (@treesW)]) secondS ≪≫
              (Functor.associator large firstS secondS ≪≫
                Functor.isoWhiskerLeft large (compPath[S, changed])))))) := by
  apply lift_interchange_upper_first
    (faithful[U, (@treesU), R, D]) (faithful[V, (@treesV), S, changed]) (faithful[U, (@treesU), S, changed])
    (coeffEval[W, (@treesW)]) (coeffEval[V, (@treesV)]) (coeffEval[U, (@treesU)])
    (resEval[z, (@treesV), (@treesW), R, D]) (resEval[a, (@treesU), (@treesV), R, D])
    (resEval[a.trans z, (@treesU), (@treesW), R, D])
    (resEval[z, (@treesV), (@treesW), S, changed]) (resEval[a, (@treesU), (@treesV), S, changed])
    (resEval[a.trans z, (@treesU), (@treesW), S, changed])
    (compCell[R, D]) (compCell[S, changed])
    (cross[z, (@treesV), (@treesW)]) (cross[a, (@treesU), (@treesV)]) (cross[a.trans z, (@treesU), (@treesW)])
  exact isoHomTransport_unique
    (isoHomTransport_trans (isoHomTransport_whiskerRight (ctxComp (compEq[R, D]) n) _)
      (ctxCross (crossEq[a.trans z, (@treesU), (@treesW)]) n))
    (isoHomTransport_trans (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans
        (isoHomTransport_whiskerLeft _ (ctxCross (crossEq[a, (@treesU), (@treesV)]) n))
        (isoHomTransport_trans (isoHomTransport_symm (isoHomTransport_associator _ _ _))
          (isoHomTransport_trans
            (isoHomTransport_whiskerRight (ctxCross (crossEq[z, (@treesV), (@treesW)]) n) _)
            (isoHomTransport_trans (isoHomTransport_associator _ _ _)
              (isoHomTransport_whiskerLeft _ (ctxComp (compEq[S, changed]) n)))))))

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
