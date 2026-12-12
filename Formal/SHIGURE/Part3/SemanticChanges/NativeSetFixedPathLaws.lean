import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryRawCoefficientCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChangeNerveCellTransport
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportCoherenceOfTargetEq

/-! # 第7章定理7.7。集合方式の全経路に対する両単位と結合律

意味側は等号による輸送だけなので、既存の全忠実な評価と自然性の正方形を使い、
元の貼合せの合成比較について三段階の一致を反映する。
-/

universe u j h b bh
noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory Opposite SetTheory NativeCopyingTotalCellReadout EvaluatedTransport

variable {K : Signature.{u}} {J : Type j} [Category.{h} J] (D : Structure K)

section

variable (I : J ⥤ ClosedFixedTheory K) (B : Type b) [Category.{bh} B] (n : ℕ)

/-- Theorem 7.7. The actual coefficient comparison transports along an equality. -/
theorem coefficientNerveId_transport {Q Q' : B} (v : Q ⟶ Q') :
    isoHomTransport (coefficientNerveId I D B v n) :=
  isoHomTransport_trans
    (changeNerveMapIso_transport (isoHomTransport_eqToIso (coefficientTotal_eq I D B v)) n)
    (changeNerveMapId_transport _ n)

/-- Theorem 7.7. The two-step coefficient comparison also transports along an equality. -/
theorem coefficientNerveComposition_transport {Q Q' Q'' : B} (v : Q ⟶ Q') (w : Q' ⟶ Q'') :
    isoHomTransport (coefficientNerveComposition I D B v w n) :=
  isoHomTransport_trans (isoHomTransport_whiskerRight (coefficientNerveId_transport D I B n v) _)
    (isoHomTransport_trans (isoHomTransport_leftUnitor _)
      (isoHomTransport_trans (coefficientNerveId_transport D I B n w)
        (isoHomTransport_symm (coefficientNerveId_transport D I B n (v ≫ w)))))

local notation "raw[" f "]" => coefficientPaths I D B f n
local notation "ev[" f "]" => coefficientNerve_naturality I D B f n
local notation "sem[" f "]" => coefficientNerve I D B f n
local notation "μ[" f "," g "]" => coefficientPathsComposition I D B f g n
local notation "ε[" U "]" => coefficientPathsUnit I D B U n
local notation "m[" f "," g "]" => coefficientNerveComposition I D B f g n
local notation "e[" U "]" => coefficientNerveId I D B (𝟙 U) n
local notation "mc[" f "," g "]" => coefficientNerveComposition_transport D I B n f g
local notation "ec[" U "]" => coefficientNerveId_transport D I B n (𝟙 U)

/-- 定理7.7。係数変更の比較の一致を反映する元の経路評価の全忠実性。 -/
private abbrev coefficientPathsFull := Functor.FullyFaithful.ofFullyFaithful (rawPathsEquivalence I D n).functor

variable {U V W X : B}

/-- 定理7.7。三段階の実際の係数変更の比較は貼り合わせる順序によらない。 -/
theorem coefficientPathsComposition_assoc (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ X) :
    (Functor.isoWhiskerRight (μ[f,g]) (raw[h]) ≪≫ μ[f ≫ g,h]) ≪≫
        eqToIso (congrArg (fun a : U ⟶ X => raw[a]) (Category.assoc f g h)) =
      Functor.associator (raw[f]) (raw[g]) (raw[h]) ≪≫
        (Functor.isoWhiskerLeft (raw[f]) (μ[g,h]) ≪≫ μ[f,g ≫ h]) := by
  apply lift_composition_coherence_of_target_eq (coefficientPathsFull D I n) (coefficientPathsFull D I n)
    (ev[f]) (ev[g]) (ev[h]) (ev[f ≫ g]) (ev[g ≫ h]) (ev[(f ≫ g) ≫ h]) (ev[f ≫ (g ≫ h)])
    (congrArg (fun a : U ⟶ X => raw[a]) (Category.assoc f g h))
    (congrArg (fun a : U ⟶ X => sem[a]) (Category.assoc f g h))
    (congr_arg_heq (fun a : U ⟶ X => ev[a]) (Category.assoc f g h))
    (m[f,g]) (m[g,h]) (m[f ≫ g,h]) (m[f,g ≫ h])
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_trans (isoHomTransport_whiskerRight (mc[f,g]) _) (mc[f ≫ g,h]))
      (isoHomTransport_eqToIso _)
  · exact isoHomTransport_trans (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (mc[g,h])) (mc[f,g ≫ h]))

/-- 定理7.7。係数変更の始域側の単位を合成しても同じ比較を得る。 -/
theorem coefficientPathsComposition_left_unit (f : U ⟶ V) :
    μ[𝟙 U,f] ≪≫ eqToIso (congrArg (fun a : U ⟶ V => raw[a]) (Category.id_comp f)) =
      Functor.isoWhiskerRight (ε[U]) (raw[f]) ≪≫ Functor.leftUnitor (raw[f]) := by
  apply lift_left_unit_coherence_of_target_eq (coefficientPathsFull D I n) (coefficientPathsFull D I n)
    (ev[𝟙 U]) (ev[f]) (ev[𝟙 U ≫ f])
    (congrArg (fun a : U ⟶ V => raw[a]) (Category.id_comp f))
    (congrArg (fun a : U ⟶ V => sem[a]) (Category.id_comp f))
    (congr_arg_heq (fun a : U ⟶ V => ev[a]) (Category.id_comp f))
    (e[U]) (m[𝟙 U,f])
  exact isoHomTransport_unique
    (isoHomTransport_trans (mc[𝟙 U,f]) (isoHomTransport_eqToIso _))
    (isoHomTransport_trans (isoHomTransport_whiskerRight (ec[U]) _) (isoHomTransport_leftUnitor _))

/-- 定理7.7。係数変更の終域側の単位を合成しても同じ比較を得る。 -/
theorem coefficientPathsComposition_right_unit (f : U ⟶ V) :
    μ[f,𝟙 V] ≪≫ eqToIso (congrArg (fun a : U ⟶ V => raw[a]) (Category.comp_id f)) =
      Functor.isoWhiskerLeft (raw[f]) (ε[V]) ≪≫ Functor.rightUnitor (raw[f]) := by
  apply lift_right_unit_coherence_of_target_eq (coefficientPathsFull D I n)
    (ev[f]) (ev[𝟙 V]) (ev[f ≫ 𝟙 V])
    (congrArg (fun a : U ⟶ V => raw[a]) (Category.comp_id f))
    (congrArg (fun a : U ⟶ V => sem[a]) (Category.comp_id f))
    (congr_arg_heq (fun a : U ⟶ V => ev[a]) (Category.comp_id f))
    (e[V]) (m[f,𝟙 V])
  exact isoHomTransport_unique
    (isoHomTransport_trans (mc[f,𝟙 V]) (isoHomTransport_eqToIso _))
    (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (ec[V])) (isoHomTransport_rightUnitor _))

end

namespace NamedContext

variable {S : ChosenInterpretations.{u} J} (n : ℕ)
  {U V W X : (NamedContext S K)ᵒᵖ}

/-- 定理7.7。文脈単位の比較は意味側の関手が恒等を保つ等式による輸送。 -/
private theorem namedUnitCell (U : (NamedContext S K)ᵒᵖ) :
    isoHomTransport (contextNerveUnit D U n) := isoHomTransport_eqToIso _

/-- 定理7.7。文脈合成の比較は意味側の関手が合成を保つ等式による輸送。 -/
private theorem namedCompCell (f : U ⟶ V) (g : V ⟶ W) :
    isoHomTransport (contextNerveComposition D f g n) := isoHomTransport_eqToIso _

local notation "raw[" f "]" => contextPathTransport D f n
local notation "ev[" f "]" => contextPathNaturality D f n

/-- 定理7.7。支持付き制限に対する経路評価の行き先となる意味側の関手。 -/
private abbrev contextNerveMap {A B : (NamedContext S K)ᵒᵖ} (f : A ⟶ B) :=
  ((nerveRows D n).map f).toFunctor

local notation "sem[" f "]" => contextNerveMap D n f
local notation "μ[" f "," g "]" => contextPathsComposition D f g n
local notation "ε[" U "]" => contextPathsUnit D U n
local notation "m[" f "," g "]" => contextNerveComposition D f g n
local notation "e[" U "]" => contextNerveUnit D U n
local notation "mc[" f "," g "]" => namedCompCell D n f g
local notation "ec[" U "]" => namedUnitCell D n U
local notation "ff[" U "]" => Functor.FullyFaithful.ofFullyFaithful (contextPathEvaluation D U n)

/-- 定理7.7。三段階の実際の文脈制限の比較は貼り合わせる順序によらない。 -/
theorem contextPathsComposition_assoc (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ X) :
    (Functor.isoWhiskerRight (μ[f,g]) (raw[h]) ≪≫ μ[f ≫ g,h]) ≪≫
        eqToIso (congrArg (fun a : U ⟶ X => raw[a]) (Category.assoc f g h)) =
      Functor.associator (raw[f]) (raw[g]) (raw[h]) ≪≫
        (Functor.isoWhiskerLeft (raw[f]) (μ[g,h]) ≪≫ μ[f,g ≫ h]) := by
  apply lift_composition_coherence_of_target_eq (ff[W]) (ff[X])
    (ev[f]) (ev[g]) (ev[h]) (ev[f ≫ g]) (ev[g ≫ h]) (ev[(f ≫ g) ≫ h]) (ev[f ≫ (g ≫ h)])
    (congrArg (fun a : U ⟶ X => raw[a]) (Category.assoc f g h))
    (congrArg (fun a : U ⟶ X => sem[a]) (Category.assoc f g h))
    (congr_arg_heq (fun a : U ⟶ X => ev[a]) (Category.assoc f g h))
    (m[f,g]) (m[g,h]) (m[f ≫ g,h]) (m[f,g ≫ h])
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_trans (isoHomTransport_whiskerRight (mc[f,g]) _) (mc[f ≫ g,h]))
      (isoHomTransport_eqToIso _)
  · exact isoHomTransport_trans (isoHomTransport_associator _ _ _)
      (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (mc[g,h])) (mc[f,g ≫ h]))

/-- 定理7.7。文脈制限の始域側の単位を合成しても同じ比較を得る。 -/
theorem contextPathsComposition_left_unit (f : U ⟶ V) :
    μ[𝟙 U,f] ≪≫ eqToIso (congrArg (fun a : U ⟶ V => raw[a]) (Category.id_comp f)) =
      Functor.isoWhiskerRight (ε[U]) (raw[f]) ≪≫ Functor.leftUnitor (raw[f]) := by
  apply lift_left_unit_coherence_of_target_eq (ff[U]) (ff[V])
    (ev[𝟙 U]) (ev[f]) (ev[𝟙 U ≫ f])
    (congrArg (fun a : U ⟶ V => raw[a]) (Category.id_comp f))
    (congrArg (fun a : U ⟶ V => sem[a]) (Category.id_comp f))
    (congr_arg_heq (fun a : U ⟶ V => ev[a]) (Category.id_comp f))
    (e[U]) (m[𝟙 U,f])
  exact isoHomTransport_unique
    (isoHomTransport_trans (mc[𝟙 U,f]) (isoHomTransport_eqToIso _))
    (isoHomTransport_trans (isoHomTransport_whiskerRight (ec[U]) _) (isoHomTransport_leftUnitor _))

/-- 定理7.7。文脈制限の終域側の単位を合成しても同じ比較を得る。 -/
theorem contextPathsComposition_right_unit (f : U ⟶ V) :
    μ[f,𝟙 V] ≪≫ eqToIso (congrArg (fun a : U ⟶ V => raw[a]) (Category.comp_id f)) =
      Functor.isoWhiskerLeft (raw[f]) (ε[V]) ≪≫ Functor.rightUnitor (raw[f]) := by
  apply lift_right_unit_coherence_of_target_eq (ff[V])
    (ev[f]) (ev[𝟙 V]) (ev[f ≫ 𝟙 V])
    (congrArg (fun a : U ⟶ V => raw[a]) (Category.comp_id f))
    (congrArg (fun a : U ⟶ V => sem[a]) (Category.comp_id f))
    (congr_arg_heq (fun a : U ⟶ V => ev[a]) (Category.comp_id f))
    (e[V]) (m[f,𝟙 V])
  exact isoHomTransport_unique
    (isoHomTransport_trans (mc[f,𝟙 V]) (isoHomTransport_eqToIso _))
    (isoHomTransport_trans (isoHomTransport_whiskerLeft _ (ec[V])) (isoHomTransport_rightUnitor _))

end NamedContext
end SHIGURE.SemanticChanges.NativeSetFixedTheory
