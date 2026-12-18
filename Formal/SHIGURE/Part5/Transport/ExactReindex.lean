import Formal.SHIGURE.Part5.Transport.ExactNative

/-!
# 構成14.4・定理14.5　可逆な原始対応による標準再添字づけ

## Implementation notes

原始名の往復に第1部の制限の合成則と恒等則を適用する。これで構造全体の
等式が得られるので、標準射の担体成分には恒等写像の型だけを移して使える。
sort ごとに任意の全単射を選ぶと、再添字づけ表示で元を保つ性質が失われる。
値と指定 Atom の条件を付加する段階でも使えるよう、逆射には既存の
`back` を使い、順方向の各元の同定を異種等式で与える。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Native

variable {I : Type u} {a b : Vocabulary I} {X : Native I}

/-- 構成14.4 の可逆な名前対応を往復すると、全ての原始宣言の解釈が元へ戻る。 -/
theorem restrict_roundtrip (e : a ≅ b) (A : Structure a.P.signature) :
    e.hom.names.restrict (e.inv.names.restrict A) = A := by
  rw [← SignatureNames.restrict_comp]
  have h : e.inv.names.comp e.hom.names = SignatureNames.identity a.P.signature :=
    congrArg (fun f : a ⟶ a => f.names) e.hom_inv_id
  rw [h, SignatureNames.restrict_identity]

/-- 定理14.5 の必須 Law の保存と反映。両向きの導出の健全性を `reduct` で使う。 -/
theorem restrict_holds_iff (e : a ≅ b) (A : Structure a.P.signature) :
    b.P.theory.Holds (e.inv.names.restrict A) ↔ a.P.theory.Holds A := by
  constructor
  · intro h
    have h' : a.P.theory.Holds (e.hom.names.restrict (e.inv.names.restrict A)) :=
      (reduct e.hom ⟨e.inv.names.restrict A, h⟩).property
    rwa [restrict_roundtrip e] at h'
  · intro h
    exact (reduct e.inv ⟨A, h⟩).property

/-- 構成14.4 の標準表示で、順方向の再添字づけから逆対応で実現を戻す。 -/
theorem reindex_symm_reindex (e : X.lang ≅ b) :
    reindex (X := reindex e) e.symm = X := by
  change mk X.lang (reduct e.hom (reduct e.inv X.model)) = mk X.lang X.model
  apply congrArg (mk X.lang)
  apply ObjectProperty.FullSubcategory.ext
  exact restrict_roundtrip e X.model.obj

/-- 構成14.4 の標準表示で、逆方向の再添字づけから順対応で実現を戻す。 -/
theorem reindex_reindex_symm (e : a ≅ X.lang) :
    reindex (X := reindex (X := X) e.symm) e = X :=
  reindex_symm_reindex (X := X) e.symm

/-- 構成14.4 の標準射の原始宣言成分。往復の等式で恒等射の余域を移す。 -/
private def forward (e : X.lang ≅ b) : X ⟶ reindex e where
  lang := e.hom
  state := cast (congrArg₂ StructureMap (Eq.refl X.model.obj)
    (restrict_roundtrip e X.model.obj).symm) (StructureMap.id _)

/-- `forward` では sort の同定だけが作用する。 -/
private theorem forward_apply (e : X.lang ≅ b) (s : X.lang.P.signature.SortType)
    (x : X.model.obj.carrier s) : HEq ((forward e).state.onSort s x) x := by
  change HEq ((cast (congrArg₂ StructureMap (Eq.refl X.model.obj)
    (restrict_roundtrip e X.model.obj).symm) (StructureMap.id _)).onSort s x) x
  rw [StructureMap.cast_onSort (Eq.refl X.model.obj) (restrict_roundtrip e X.model.obj).symm]
  exact cast_heq _ _

/-- 構成14.4 の再添字づけの標準同型。名前対応の可逆性と各担体での同定を使う。 -/
def reindexIso (e : X.lang ≅ b) : X ≅ reindex e where
  hom := forward e
  inv := back e
  hom_inv_id := by
    refine Hom.ext e.hom_inv_id ?_
    intro s x
    rw [comp_apply, id_apply]
    exact forward_apply e s x
  inv_hom_id := by
    refine Hom.ext e.inv_hom_id ?_
    intro s x
    rw [comp_apply, id_apply]
    exact forward_apply e (e.inv.names.onSort s) x

/-- `reindexIso` の標準射は与えられた原始対応の上にある。 -/
theorem reindexIso_hom_lang (e : X.lang ≅ b) : (reindexIso e).hom.lang = e.hom := rfl

/-- `reindexIso` の逆射は逆対応で添字を読む `back` である。 -/
theorem reindexIso_inv (e : X.lang ≅ b) : (reindexIso e).inv = back e := rfl

/-- `reindexIso` の標準射は対応する sort 間で各担体の元を保つ。 -/
theorem reindexIso_hom_apply (e : X.lang ≅ b) (s : X.lang.P.signature.SortType)
    (x : X.model.obj.carrier s) : HEq ((reindexIso e).hom.state.onSort s x) x :=
  forward_apply e s x

end SHIGURE.Transport.Exact.Native
