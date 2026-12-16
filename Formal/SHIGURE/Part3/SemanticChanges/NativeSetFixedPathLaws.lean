import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryRawCoefficientCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChangeNerveCellTransport
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportCoherenceOfTargetEq

/-! # 第7章定理7.7。集合方式の全経路に対する両単位と結合律

意味側は等号による輸送だけなので、既存の充満忠実な評価と自然性の正方形を使い、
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

/-- Theorem 7.7 coefficient helper. The raw path equivalence supplies full faithfulness for lifting
coherence from the constant Set family. -/
private abbrev coefficientPathsFull := Functor.FullyFaithful.ofFullyFaithful (rawPathsEquivalence I D n).functor

variable {U V W X : B}

/-- Theorem 7.7 coefficient associativity. Evaluate the two pastings on chains and use associativity
of the three base arrows to align their targets. -/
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

/-- Theorem 7.7 coefficient source unit. The identity before a coefficient arrow can be removed by
the lifted unit using the base left identity. -/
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

/-- Theorem 7.7 coefficient target unit. The base right identity aligns the composite with the
comparison obtained by removing the final identity action. -/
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

/-- Theorem 7.7 restriction helper. The nerve row's identity law produces the transport used to
verify both unit equations on paths. -/
private theorem namedUnitCell (U : (NamedContext S K)ᵒᵖ) :
    isoHomTransport (contextNerveUnit D U n) := isoHomTransport_eqToIso _

/-- Theorem 7.7 composition helper. The nerve row's functoriality expresses the compositor of two
supported restrictions as transport along equality. -/
private theorem namedCompCell (f : U ⟶ V) (g : V ⟶ W) :
    isoHomTransport (contextNerveComposition D f g n) := isoHomTransport_eqToIso _

local notation "raw[" f "]" => contextPathTransport D f n
local notation "ev[" f "]" => contextPathNaturality D f n

/-- Theorem 7.7 semantic functor. Evaluate a supported inclusion in the degree-n nerve row to obtain
the target operation for path naturality. -/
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

/-- Theorem 7.7 context associativity. Fully faithful evaluation detects the equality of both
pastings for three composable supported restrictions. -/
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

/-- Theorem 7.7 context source unit. Evaluate the path comparison for an initial reflexive inclusion
using the identity law of the nerve row. -/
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

/-- Theorem 7.7 context target unit. The semantic right unit determines the lifted comparison for a
restriction followed by a reflexive inclusion. -/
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
