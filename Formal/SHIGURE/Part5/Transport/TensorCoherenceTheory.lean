import Formal.SHIGURE.Part5.Transport.TensorCoherence
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDomainFamily

/-!
# 定理14.2　指定部分加群を保つ理論解釈と係数変更の整合

## Implementation notes

第7章の全域プログラムの代入に、関係と部分操作の名前の合成を加える。
入力と出力の移送を第7章の線形比較で同定した後、構造の等号から得られる射で
両経路を比較する。Law を課す前の図式で示すため、全係数での単射性は必要ない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] {S T W Z : Signature.{u}}

/-- 定理14.2 の恒等解釈。全域プログラムと指定部分加群の名前をともに固定する。 -/
def tensorNamedId (k : Type u) (S : Signature.{u}) : SpecifiedDomainSubstitution k S S where
  toSubstitution := Substitution.ofNames (SignatureNames.identity S)
  relation := id
  partialOp := id
  relationInputs _ := List.map_id _
  partialInputs _ := List.map_id _
  partialOutput _ := rfl

/-- 定理14.2 の理論解釈の合成。全域操作と量ではテンソル式の代入を使う。 -/
def tensorNamedComp (i : SpecifiedDomainSubstitution k S T)
    (j : SpecifiedDomainSubstitution k T W) : SpecifiedDomainSubstitution k S W where
  toSubstitution := j.toSubstitution.comp i.toSubstitution
  relation := j.relation ∘ i.relation
  partialOp := j.partialOp ∘ i.partialOp
  relationInputs r := (List.map_map (f := i.onSort) (g := j.onSort)).symm.trans
    ((congrArg (List.map j.onSort) (i.relationInputs r)).trans (j.relationInputs _))
  partialInputs p := (List.map_map (f := i.onSort) (g := j.onSort)).symm.trans
    ((congrArg (List.map j.onSort) (i.partialInputs p)).trans (j.partialInputs _))
  partialOutput p := (congrArg j.onSort (i.partialOutput p)).trans (j.partialOutput _)

/-- 入力の恒等な名前変更は冪等な同型なので恒等写像となる。 -/
private theorem named_inputs_id (A : TensorStructure k S) (Γ : List S.SortType)
    (x : InputTensor k A.carrier Γ) :
    domainInputs (S := S) A id Γ Γ (List.map_id Γ) x = x := by
  apply (domainInputs (S := S) A id Γ Γ (List.map_id Γ)).injective
  exact Specified.domainInputs_comp (S := S) A (tensorNamedId k S).toSubstitution id
    (List.map_id Γ) (List.map_id Γ) (List.map_id Γ) x

/-- 恒等解釈による引き戻しは指定した関係、定義域および部分操作の値を固定する。 -/
theorem tensor_named_pull_id (A : Diagrams k S) : (domainPullback (tensorNamedId k S)).obj A = A := by
  let L := domainStructure (tensorNamedId k S) A
  have hr : L.rel = A.rel := funext fun r => Submodule.ext fun x =>
    iff_of_eq (congrArg (fun z => z ∈ A.rel r) (named_inputs_id A.toTensorStructure _ x))
  have hd : L.dom = A.dom := funext fun p => Submodule.ext fun x =>
    iff_of_eq (congrArg (fun z => z ∈ A.dom p) (named_inputs_id A.toTensorStructure _ x))
  refine domainData_ext (A := L) (B := A) (Functor.congr_obj pullback_id A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor k L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u)) (v := L.partialValue)
    (w := A.partialValue) hd
  intro p x y hxy
  apply congrArg (A.partialValue p)
  apply Subtype.ext
  exact (named_inputs_id A.toTensorStructure _ x.val).trans hxy

/-- 定理14.2 の合成比較。入力の並べ替えと出力の型の移送を合成し、部分操作を同定する。 -/
theorem tensor_named_pull_comp (i : SpecifiedDomainSubstitution k S T)
    (j : SpecifiedDomainSubstitution k T W) (A : Diagrams k W) :
    (domainPullback i).obj ((domainPullback j).obj A) = (domainPullback (tensorNamedComp i j)).obj A := by
  let L := domainStructure i (domainStructure j A)
  let N := domainStructure (tensorNamedComp i j) A
  have hr : L.rel = N.rel := funext fun r => Submodule.ext fun x =>
    iff_of_eq (congrArg (fun z => z ∈ A.rel (j.relation (i.relation r)))
      (Specified.domainInputs_comp (S := S) A.toTensorStructure j.toSubstitution i.onSort
        (i.relationInputs r) (j.relationInputs _) ((tensorNamedComp i j).relationInputs r) x))
  have hd : L.dom = N.dom := funext fun p => Submodule.ext fun x =>
    iff_of_eq (congrArg (fun z => z ∈ A.dom (j.partialOp (i.partialOp p)))
      (Specified.domainInputs_comp (S := S) A.toTensorStructure j.toSubstitution i.onSort
        (i.partialInputs p) (j.partialInputs _) ((tensorNamedComp i j).partialInputs p) x))
  refine domainData_ext (A := L) (B := N)
    (Functor.congr_obj (pullback_comp i.toSubstitution j.toSubstitution) A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor k L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u)) (v := L.partialValue)
    (w := N.partialValue) hd
  intro p x y hxy
  refine (Specified.domainOutputTransport_comp A.carrier j.onSort
    (i.partialOutput p) (j.partialOutput _) _).trans ?_
  apply congrArg (fun z => (eqToIso (congrArg A.carrier ((tensorNamedComp i j).partialOutput p).symm)).hom z)
  apply congrArg (A.partialValue _)
  apply Subtype.ext
  exact (Specified.domainInputs_comp A.toTensorStructure j.toSubstitution i.onSort (i.partialInputs p)
    (j.partialInputs _) ((tensorNamedComp i j).partialInputs p) x.val).trans (congrArg _ hxy)

/-- 係数変更後の恒等解釈も指定定義域を含む構造を固定する。 -/
private theorem named_change_id (b : k →+* R) (A : Diagrams R S) :
    (domainPullback ((tensorNamedId k S).mapScalars b)).obj A = A := by
  have e : (tensorNamedId k S).mapScalars b = tensorNamedId R S :=
    tensor_subst_ext (mapScalars_names (SignatureNames.identity S) b) rfl rfl
  rw [e, tensor_named_pull_id]

/-- 係数変更後に理論を合成しても、合成プログラムの係数変更で同じ構造を得る。 -/
theorem tensor_named_change_comp (i : SpecifiedDomainSubstitution k S T)
    (j : SpecifiedDomainSubstitution k T W) (b : k →+* R) (A : Diagrams R W) :
    (domainPullback (i.mapScalars b)).obj ((domainPullback (j.mapScalars b)).obj A) =
      (domainPullback ((tensorNamedComp i j).mapScalars b)).obj A := by
  have e : (tensorNamedComp i j).mapScalars b = tensorNamedComp (i.mapScalars b) (j.mapScalars b) :=
    tensor_subst_ext (mapScalars_comp_subst i.toSubstitution j.toSubstitution b) rfl rfl
  rw [e, tensor_named_pull_comp]

variable [Algebra k R]

/-- 定理14.2 の理論の単位条件。指定係数への変更の前後で恒等解釈を消去できる。 -/
theorem tensor_named_theory_unit (A : Diagrams k S)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    (tensorNamedAt (tensorNamedId k S) A h).hom ≫
        eqToHom (named_change_id (algebraMap k R) (extendTensorAt R A h)) =
      extendTensorMapAt (tensor_named_injective (tensorNamedId k S) A h) h
        (eqToHom (tensor_named_pull_id A)) := by
  rw [tensorNamedAt_hom, tensor_map_transport, eqToHom_trans]

/-- 定理14.2 の理論の二段階整合。各引き戻しで交換する経路を合成解釈での交換と比較する。 -/
theorem tensor_named_theory_pair (i : SpecifiedDomainSubstitution k S T)
    (j : SpecifiedDomainSubstitution k T W) (A : Diagrams k W)
    (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    let hj := tensor_named_injective j A h
    let b := algebraMap k R
    (tensorNamedAt i ((domainPullback j).obj A) hj).hom ≫
        (domainPullback (i.mapScalars b)).map (tensorNamedAt j A h).hom ≫
        eqToHom (tensor_named_change_comp i j b (extendTensorAt R A h)) =
      extendTensorMapAt (tensor_named_injective i (domainStructure j A) hj)
        (tensor_named_injective (tensorNamedComp i j) A h) (eqToHom (tensor_named_pull_comp i j A)) ≫
        (tensorNamedAt (tensorNamedComp i j) A h).hom := by
  intro hj b
  simp only [tensorNamedAt_hom, tensor_map_transport, eqToHom_map, eqToHom_trans]

/-- 定理14.2 の理論の三段階整合。内側の合成比較にも外側の引き戻しを適用する。 -/
theorem tensor_named_theory_triple (i : SpecifiedDomainSubstitution k S T)
    (j : SpecifiedDomainSubstitution k T W) (l : SpecifiedDomainSubstitution k W Z)
    (A : Diagrams k Z) (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    let B := (domainPullback l).obj A
    let D := (domainPullback j).obj B
    let hl := tensor_named_injective l A h
    let hj := tensor_named_injective j B hl
    let b := algebraMap k R
    let E : Diagrams R Z := extendTensorAt R A h
    let U := domainPullback (i.mapScalars b)
    let V := domainPullback (j.mapScalars b)
    (tensorNamedAt i D hj).hom ≫ U.map (tensorNamedAt j B hl).hom ≫
        U.map (V.map (tensorNamedAt l A h).hom) ≫
        U.map (eqToHom (tensor_named_change_comp j l b E)) ≫
        eqToHom (tensor_named_change_comp i (tensorNamedComp j l) b E) =
      extendTensorMapAt (tensor_named_injective i D hj)
        (tensor_named_injective (tensorNamedComp i (tensorNamedComp j l)) A h)
        (eqToHom ((congrArg (domainPullback i).obj (tensor_named_pull_comp j l A)).trans
          (tensor_named_pull_comp i (tensorNamedComp j l) A))) ≫
        (tensorNamedAt (tensorNamedComp i (tensorNamedComp j l)) A h).hom := by
  intro B D hl hj b E U V
  simp only [tensorNamedAt_hom, tensor_map_transport, eqToHom_map, eqToHom_trans]

end SHIGURE.Transport
