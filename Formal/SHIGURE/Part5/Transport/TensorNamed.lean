import Formal.SHIGURE.Part5.Transport.TensorDomains

/-!
# 定理14.2　テンソルの指定定義域の名前対応と自然性

## Implementation notes

対象ごとに指定した係数変更が可能な任意の図式に対して比較する。
これにより第7章の Law モデルの忘却関手のような入力にも、同じ証明を使える。
部分操作のグラフは入力テンソルと出力の組を固定して読み、定義可能性と
値の一致を同時に運ぶ。分裂時には第4章の全係数上の構成も比較に使える。
-/

open CategoryTheory
open scoped TensorProduct
universe u v w
noncomputable section
namespace SHIGURE.Transport
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {S T : Signature.{u}}

/-- 定理14.2 の関係の名前対応。任意の変更後入力について成立を保存し反映する。 -/
theorem tensor_named_relation_iff (i : SpecifiedDomainSubstitution k S T)
    (A : TensorDomainStructure k T) (r : S.Rel)
    (x : InputTensor R (extendCarriers k (A.carrier ∘ i.onSort) R) (S.relInputs r)) :
    x ∈ extendedDomain R ((domainStructure i A).rel r).subtype ↔
      domainInputs (extendStructure k R A.toTensorStructure) i.onSort _ _ (i.relationInputs r) x ∈
        extendedDomain R (A.rel (i.relation r)).subtype :=
  tensor_named_mem_iff A.toTensorStructure i.onSort _ _ (i.relationInputs r) (A.rel _) x

/-- 定理14.2。比較の両側で入力と出力を固定し、部分操作の定義可能性と値をともに反映する。 -/
theorem tensor_named_graph_iff (i : SpecifiedDomainSubstitution k S T)
    (A : TensorDomainStructure k T)
    (hA : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) (p : S.Partial)
    (x : InputTensor R (extendCarriers k (A.carrier ∘ i.onSort) R) (S.partialArity p).inputs)
    (y : R ⊗[k] A.carrier (i.onSort (S.partialArity p).output)) :
    let L := extendTensorAt R (domainStructure i A) (tensor_named_injective i A hA)
    let N := domainStructure (i.mapScalars (algebraMap k R)) (extendTensorAt R A hA)
    (∃ h : x ∈ L.dom p, L.partialValue p ⟨x, h⟩ = y) ↔
      (∃ h : x ∈ N.dom p, N.partialValue p ⟨x, h⟩ = y) := by
  intro L N
  have mem : x ∈ L.dom p ↔ x ∈ N.dom p :=
    tensor_named_mem_iff A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom _) x
  have value (h : x ∈ L.dom p) (g : x ∈ N.dom p) :
      L.partialValue p ⟨x, h⟩ = N.partialValue p ⟨x, g⟩ :=
    tensor_named_value A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom (i.partialOp p))
      (hA _) (i.partialOutput p) (A.partialValue _) ⟨x, h⟩ ⟨x, g⟩ rfl
  constructor
  · rintro ⟨h, he⟩
    exact ⟨mem.mp h, (value h (mem.mp h)).symm.trans he⟩
  · rintro ⟨g, he⟩
    exact ⟨mem.mpr g, (value (mem.mpr g) g).trans he⟩

/-- 定理14.2。名前で指定した関係の包含が分裂すれば、その逆像の包含も全係数で単射。 -/
theorem tensor_named_split_relation (i : SpecifiedDomainSubstitution k S T)
    (A : TensorDomainStructure k T) (r : S.Rel)
    (g : InputTensor k A.carrier (T.relInputs (i.relation r)) →ₗ[k] A.rel (i.relation r))
    (hg : g.comp (A.rel (i.relation r)).subtype = LinearMap.id) :
    UniversallyInjective ((domainStructure i A).rel r).subtype := by
  intro R _ _
  exact tensor_comap_injective (domainInputs A.toTensorStructure i.onSort _ _ (i.relationInputs r))
    (A.rel (i.relation r)) (universallyInjective_of_retraction _ g hg R)

/-- 定理14.2 の分裂の場合。各部分操作の分裂から第4章の全係数での実現条件を導く。 -/
theorem tensor_split_admits (A : TensorDomainStructure k T)
    (h : ∀ p, ∃ g : InputTensor k A.carrier (T.partialArity p).inputs →ₗ[k] A.dom p,
      g.comp (A.dom p).subtype = LinearMap.id) :
    A.AdmitsBaseChange := by
  intro p
  obtain ⟨g, hg⟩ := h p
  exact universallyInjective_of_retraction _ g hg

/-- 分裂する部分操作の名前対応。引き戻した包含が全係数で単射であり、
今回の係数での実現は第7章の指定定義域の比較と同じ構造を与える。 -/
theorem tensor_named_split (R : Type u) [CommRing R] [Algebra k R]
    (i : SpecifiedDomainSubstitution k S T) (A : TensorDomainStructure k T)
    (h : ∀ p, ∃ g : InputTensor k A.carrier (T.partialArity p).inputs →ₗ[k] A.dom p,
      g.comp (A.dom p).subtype = LinearMap.id) :
    ∃ h' : (domainStructure i A).AdmitsBaseChange,
      extendTensorAt R (domainStructure i A) (fun p => h' p R) =
        domainStructure (i.mapScalars (algebraMap k R))
          (TensorDomainStructure.extend R A (tensor_split_admits A h)) :=
  ⟨domain_admits_baseChange i A (tensor_split_admits A h),
    domain_coefficient_square i A (tensor_split_admits A h)⟩

section Naturality

variable {A B : Diagrams k T}

/-- 図式の射の部分加群への因子分解を係数変更して、像への所属を得る。 -/
private theorem tensor_factor_mem (f : A.toTensorStructure ⟶ B.toTensorStructure)
    {Γ : List T.SortType} {P : Submodule k (InputTensor k A.carrier Γ)}
    {Q : Submodule k (InputTensor k B.carrier Γ)} (g : P →ₗ[k] Q)
    (h : Q.subtype.comp g = (inputMap f Γ).comp P.subtype)
    (x : extendedDomain R P.subtype) :
    inputMap (extendStructureMap R f) Γ x.val ∈ extendedDomain R Q.subtype := by
  obtain ⟨d, hd⟩ := x.property
  refine ⟨g.baseChange R d, ?_⟩
  have sq := DFunLike.congr_fun (extendDomainMap_factor (R := R) f.onSort P.subtype Q.subtype g h) d
  exact sq.trans (congrArg _ hd)

/-- `extendTensorAt` の射への作用。両端で指定した係数に関してのみ包含の単射性を使う。 -/
def extendTensorMapAt (hA : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (hB : ∀ p, Function.Injective ((B.dom p).subtype.baseChange R)) (f : A ⟶ B) :
    (show Diagrams R T from extendTensorAt R A hA) ⟶
      (show Diagrams R T from extendTensorAt R B hB) := by
  let f₀ := forgetHom f
  let fR := extendStructureMap R f₀
  have rel r (x : (extendTensorAt R A hA).rel r) :
      inputMap fR (T.relInputs r) x.val ∈ (extendTensorAt R B hB).rel r := by
    obtain ⟨g, hg⟩ := rel_factor f r
    exact tensor_factor_mem (A := A) (B := B) f₀ g hg x
  have dom p (x : (extendTensorAt R A hA).dom p) :
      inputMap fR (T.partialArity p).inputs x.val ∈ (extendTensorAt R B hB).dom p := by
    obtain ⟨g, hg, _⟩ := dom_factor f p
    exact tensor_factor_mem (A := A) (B := B) f₀ g hg x
  refine homOfLinearMaps fR rel dom ?_
  intro p x
  obtain ⟨d, hd⟩ := x.property
  obtain ⟨g, hg, hv⟩ := dom_factor f p
  let y := factorThrough (inputMap fR _) (dom p) x
  have hy : extendDomainMap R (B.dom p).subtype (g.baseChange R d) = y.val :=
    (DFunLike.congr_fun (extendDomainMap_factor (R := R) f₀.onSort (A.dom p).subtype
      (B.dom p).subtype g hg) d).trans (congrArg _ hd)
  have e := congrArg (fun m : A.dom p →ₗ[k] _ => m.baseChange R) hv
  change ((B.partialValue p).comp g).baseChange R = ((f₀.onSort _).comp (A.partialValue p)).baseChange R at e
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at e
  exact (congrArg (fR.onSort _) (tensorPartialAt_apply (A.dom p) (A.partialValue p) (hA p) x d hd)).trans
    ((DFunLike.congr_fun e d).symm.trans
      (tensorPartialAt_apply (B.dom p) (B.partialValue p) (hB p) y _ hy).symm)

/-- `extendTensorMapAt` が各 sort に与える線形写像。関手則はこの計算で判定できる。 -/
theorem extendTensorMapAt_onSort (hA : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (hB : ∀ p, Function.Injective ((B.dom p).subtype.baseChange R)) (f : A ⟶ B)
    (s : T.SortType) : ((extendTensorMapAt hA hB f).val s).hom = ((f.val s).hom).baseChange R :=
  rfl

variable {C : Type v} [Category.{w} C]

/-- 定理14.2 の指定係数で実現可能な図式に対し、全ての構造保存射を同時に送る。 -/
def extendTensorDiagramAt (R : Type u) [CommRing R] [Algebra k R] (F : C ⥤ Diagrams k T)
    (h : ∀ X p, Function.Injective (((F.obj X).dom p).subtype.baseChange R)) : C ⥤ Diagrams R T where
  obj X := extendTensorAt R (F.obj X) (h X)
  map f := extendTensorMapAt (h _) (h _) (F.map f)
  map_id X := by
    rw [F.map_id]
    apply TensorDomainStructure.hom_ext
    intro s
    rw [extendTensorMapAt_onSort]
    exact LinearMap.baseChange_id
  map_comp f g := by
    rw [F.map_comp]
    apply TensorDomainStructure.hom_ext
    intro s
    rw [extendTensorMapAt_onSort]
    exact LinearMap.baseChange_comp (A := R) (((F.map f).val s).hom) (((F.map g).val s).hom)

/-- 指定定義域の図式の射は両端の同定後、sort ごとの写像で決まる。 -/
private theorem tensor_arrow_heq {A B D E : Diagrams R S} (ha : A = D) (hb : B = E)
    {f : A ⟶ B} {g : D ⟶ E} (h : HEq f.val g.val) : HEq f g := by
  subst D E
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

/-- 定理14.2 の名前対応の自然同型。係数変更での包含の単射性を対象ごとに仮定する。
自然性には関係や部分操作を保存する任意の図式の射を使える。 -/
def tensorNamedIso (i : SpecifiedDomainSubstitution k S T) (F : C ⥤ Diagrams k T)
    (h : ∀ X p, Function.Injective (((F.obj X).dom p).subtype.baseChange R)) :
    extendTensorDiagramAt R (F ⋙ domainPullback i) (fun X => tensor_named_injective i (F.obj X) (h X)) ≅
      extendTensorDiagramAt R F h ⋙ domainPullback (i.mapScalars (algebraMap k R)) := by
  have obj (X : C) := tensor_named_square i (F.obj X) (h X)
  exact eqToIso (Functor.hext obj fun X Y _ => tensor_arrow_heq (obj X) (obj Y) HEq.rfl)

/-- 指定部分加群の図式の同定が担体に誘導する射を計算する。 -/
private theorem tensor_diagram_eqToHom {X Y : Diagrams R S} (e : X = Y) (s : S.SortType) :
    (eqToHom e).val s = eqToHom (congrArg (fun Z : Diagrams R S => Z.carrier s) e) := by
  cases e
  rfl

/-- 定理14.2 の自然同型は各 sort の拡大加群で恒等写像を与える。
従って `tensor_named_graph_iff` の入力と出力は同じ担体上で比較できる。 -/
theorem tensorNamedIso_onSort (i : SpecifiedDomainSubstitution k S T) (F : C ⥤ Diagrams k T)
    (h : ∀ X p, Function.Injective (((F.obj X).dom p).subtype.baseChange R))
    (X : C) (s : S.SortType) :
    (((tensorNamedIso i F h).hom.app X).val s).hom =
      (LinearMap.id : R ⊗[k] (F.obj X).carrier (i.onSort s) →ₗ[R]
        R ⊗[k] (F.obj X).carrier (i.onSort s)) := by
  rw [tensorNamedIso, eqToIso.hom, eqToHom_app, tensor_diagram_eqToHom]
  rfl

end Naturality
end SHIGURE.Transport
