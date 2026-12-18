import Formal.SHIGURE.Part5.Transport.ExactNative
import Formal.SHIGURE.Part1.PullbackComparison

/-!
# 構成14.4　原始名の対応に沿う評価 Atom の輸送

## Implementation notes

指定した事実の保存を全体圏の射に課すため、まず指定前の全ての事実を関手で送る。
宣言名だけでは同じ宣言の異なる入力を区別できないので、第1章の
`StructureMap.mapAtom` で入力と値を制限先に送り、`ambientFact` で元の署名から
対応先の署名に移す。関手律では、グラフの出力が入力から一意に決まることを使う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Native

variable {I : Type u} {X Y Z : Native I}

/-- 構成14.4 の型保存から、制限で戻された値を対応先の出力型に移す。 -/
private theorem output_eq {A B : Type u} (h : A = B) {x : A} {y : B}
    (e : cast h.symm y = x) : y = cast h x := by
  cases h
  exact e

/-- 構成14.4 の名前対応で、制限した構造の評価を対応先の宣言の評価として読む。
部分操作では定義域への所属を入力と一緒に運ぶ。 -/
def ambientFact {S T : Signature.{u}} (n : SignatureNames S T) (A : Structure T) :
    EvaluationAtom (n.restrict A) → EvaluationAtom A
  | .state s x => .state (n.onSort s) x
  | .total a xs x e =>
    .total (n.onTotal a) (congrArg Arity.inputs (n.totalArity a) ▸ xs.mapSorts n.onSort)
      (cast (congrArg (fun ar => A.carrier ar.output) (n.totalArity a)) x)
      (output_eq _ ((n.restrict_total_apply A a xs).symm.trans e))
  | .relation r xs e =>
    .relation (n.onRel r) (n.relInputs r ▸ xs.mapSorts n.onSort)
      ((n.restrict_relation_mem_iff A r xs).mp e)
  | .partialDomain p xs e =>
    .partialDomain (n.onPartial p) (congrArg Arity.inputs (n.partialArity p) ▸ xs.mapSorts n.onSort)
      ((n.restrict_partialDomain_mem_iff A p xs).mp e)
  | .partialGraph p xs x e =>
    .partialGraph (n.onPartial p)
      ⟨congrArg Arity.inputs (n.partialArity p) ▸ xs.val.mapSorts n.onSort,
        (n.restrict_partialDomain_mem_iff A p xs.val).mp xs.property⟩
      (cast (congrArg (fun ar => A.carrier ar.output) (n.partialArity p)) x)
      (output_eq _ ((n.restrict_partialValue_apply A p xs).symm.trans e))
  | .quantity q xs x e =>
    .quantity (n.onQuantity q) (congrArg Arity.inputs (n.quantityArity q) ▸ xs.mapSorts n.onSort)
      (cast (congrArg (fun ar => A.carrier ar.output) (n.quantityArity q)) x)
      (output_eq _ ((n.restrict_quantity_apply A q xs).symm.trans e))

/-- 構成14.4 の構造保存射で、入力の各成分と出力に同じ担体写像族を適用する。 -/
def mapFact (f : X ⟶ Y) (t : EvaluationAtom X.model.obj) : EvaluationAtom Y.model.obj :=
  ambientFact f.lang.names Y.model.obj (f.state.mapAtom t)

/-- `mapFact` の入力に現れる型変更を、第1部の変数位置による引き戻しで計算する。 -/
private theorem retype_eq_pull {S : Type u} {A : S → Type u} {Γ Δ : List S}
    (h : Γ = Δ) (xs : Assignment A Γ) :
    (h ▸ xs : Assignment A Δ) = xs.pull (Renaming.castContext h.symm) := by
  cases h
  rfl

/-- 構成14.4 の入力の輸送。各座標を送った後、宣言の入力型の一致を用いる。 -/
def mapInputs (f : X ⟶ Y) {Γ : List X.lang.P.signature.SortType}
    {Δ : List Y.lang.P.signature.SortType} (xs : Assignment X.model.obj.carrier Γ)
    (h : Γ.map f.lang.names.onSort = Δ) : Assignment Y.model.obj.carrier Δ :=
  h ▸ Assignment.mapSorts (X := Y.model.obj.carrier) f.lang.names.onSort (xs.map f.state.onSort)

/-- `mapFact` の恒等律に使う入力位置ごとの恒等律。 -/
theorem mapInputs_id {Γ : List X.lang.P.signature.SortType}
    (xs : Assignment X.model.obj.carrier Γ) (h : Γ.map id = Γ) :
    mapInputs (𝟙 X) xs h = xs := by
  have same : xs.map (𝟙 X : X ⟶ X).state.onSort = xs :=
    Assignment.ext fun i => id_apply X _ (xs i)
  exact (retype_eq_pull h ((xs.map (𝟙 X : X ⟶ X).state.onSort).mapSorts id)).trans
    ((Assignment.mapSorts_id_pull _).trans same)

/-- `mapFact` の合成律に使う入力位置ごとの合成律。各型の一致は射の arity 条件による。 -/
theorem mapInputs_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    {Γ : List X.lang.P.signature.SortType} {Δ : List Y.lang.P.signature.SortType}
    {Λ : List Z.lang.P.signature.SortType} (xs : Assignment X.model.obj.carrier Γ)
    (h : Γ.map f.lang.names.onSort = Δ) (k : Δ.map g.lang.names.onSort = Λ)
    (hk : Γ.map (f ≫ g).lang.names.onSort = Λ) :
    mapInputs (f ≫ g) xs hk = mapInputs g (mapInputs f xs h) k := by
  cases h
  cases k
  let n := f.lang.names.onSort
  let m := g.lang.names.onSort
  let ys : Assignment (Y.model.obj.carrier ∘ n) Γ := xs.map f.state.onSort
  let zs : Assignment (Z.model.obj.carrier ∘ m ∘ n) Γ := xs.map (f ≫ g).state.onSort
  have same : zs = ys.map (fun s => g.state.onSort (n s)) :=
    Assignment.ext fun i => comp_apply f g _ (xs i)
  refine (retype_eq_pull hk (zs.mapSorts (m ∘ n))).trans ?_
  refine (Assignment.mapSorts_comp_pull (Y := Z.model.obj.carrier) n m zs).trans ?_
  refine congrArg (Assignment.mapSorts (X := Z.model.obj.carrier) m) ?_
  exact (congrArg (Assignment.mapSorts (X := Z.model.obj.carrier ∘ m) n) same).trans
    (Assignment.mapSorts_map n ys g.state.onSort)

/-- `mapFact` の関係と定義域の事実は、同じ宣言で入力が一致すれば等しい。 -/
private theorem mem_congr {A B : Type u} (P : A → Prop) (mk : ∀ a, P a → B)
    {a b : A} {ha : P a} {hb : P b} (h : a = b) : mk a ha = mk b hb := by
  cases h
  rfl

/-- `mapFact` の全操作、部分操作、量のグラフでは、同じ入力の二つの値は一致する。 -/
private theorem graph_congr {A B C : Type u} (v : A → B) (mk : ∀ a b, v a = b → C)
    {a a' : A} {b b' : B} {e : v a = b} {e' : v a' = b'} (h : a = a') :
    mk a b e = mk a' b' e' := by
  cases h
  cases e
  cases e'
  rfl

/-- 構成14.4 の恒等射は宣言、全入力位置、値を保つ。 -/
theorem mapFact_id (t : EvaluationAtom X.model.obj) : mapFact (𝟙 X) t = t := by
  let n := (𝟙 X : X ⟶ X).lang.names
  cases t with
  | state s x => exact congrArg (EvaluationAtom.state s) (id_apply X s x)
  | total a xs x e =>
    exact graph_congr (X.model.obj.total a) (EvaluationAtom.total a)
      (mapInputs_id xs (congrArg Arity.inputs (n.totalArity a)))
  | relation r xs e =>
    exact mem_congr (fun z => z ∈ X.model.obj.relation r) (EvaluationAtom.relation r)
      (mapInputs_id xs (n.relInputs r))
  | partialDomain p xs e =>
    exact mem_congr (fun z => z ∈ X.model.obj.partialDomain p) (EvaluationAtom.partialDomain p)
      (mapInputs_id xs (congrArg Arity.inputs (n.partialArity p)))
  | partialGraph p xs x e =>
    exact graph_congr (X.model.obj.partialValue p) (EvaluationAtom.partialGraph p)
      (Subtype.ext (mapInputs_id xs.val (congrArg Arity.inputs (n.partialArity p))))
  | quantity q xs x e =>
    exact graph_congr (X.model.obj.quantity q) (EvaluationAtom.quantity q)
      (mapInputs_id xs (congrArg Arity.inputs (n.quantityArity q)))

/-- 構成14.4 の二射の合成は、各種の事実の逐次輸送を与える。 -/
theorem mapFact_comp (f : X ⟶ Y) (g : Y ⟶ Z) (t : EvaluationAtom X.model.obj) :
    mapFact (f ≫ g) t = mapFact g (mapFact f t) := by
  let n := f.lang.names
  let m := g.lang.names
  let l := (f ≫ g).lang.names
  cases t with
  | state s x => exact congrArg (EvaluationAtom.state (l.onSort s)) (comp_apply f g s x)
  | total a xs x e =>
    exact graph_congr (Z.model.obj.total (l.onTotal a)) (EvaluationAtom.total (l.onTotal a))
      (mapInputs_comp f g xs (congrArg Arity.inputs (n.totalArity a))
        (congrArg Arity.inputs (m.totalArity (n.onTotal a))) (congrArg Arity.inputs (l.totalArity a)))
  | relation r xs e =>
    exact mem_congr (fun z => z ∈ Z.model.obj.relation (l.onRel r)) (EvaluationAtom.relation (l.onRel r))
      (mapInputs_comp f g xs (n.relInputs r) (m.relInputs (n.onRel r)) (l.relInputs r))
  | partialDomain p xs e =>
    exact mem_congr (fun z => z ∈ Z.model.obj.partialDomain (l.onPartial p))
      (EvaluationAtom.partialDomain (l.onPartial p))
      (mapInputs_comp f g xs (congrArg Arity.inputs (n.partialArity p))
        (congrArg Arity.inputs (m.partialArity (n.onPartial p))) (congrArg Arity.inputs (l.partialArity p)))
  | partialGraph p xs x e =>
    exact graph_congr (Z.model.obj.partialValue (l.onPartial p)) (EvaluationAtom.partialGraph (l.onPartial p))
      (Subtype.ext (mapInputs_comp f g xs.val (congrArg Arity.inputs (n.partialArity p))
        (congrArg Arity.inputs (m.partialArity (n.onPartial p))) (congrArg Arity.inputs (l.partialArity p))))
  | quantity q xs x e =>
    exact graph_congr (Z.model.obj.quantity (l.onQuantity q)) (EvaluationAtom.quantity (l.onQuantity q))
      (mapInputs_comp f g xs (congrArg Arity.inputs (n.quantityArity q))
        (congrArg Arity.inputs (m.quantityArity (n.onQuantity q))) (congrArg Arity.inputs (l.quantityArity q)))

/-- 構成14.4 と定理14.5 で指定する評価 Atom の全体を、任意の構造保存射で送る関手。 -/
def facts (I : Type u) : Native I ⥤ Type u where
  obj X := EvaluationAtom X.model.obj
  map f := asHom (mapFact f)
  map_id X := by
    ext t
    exact mapFact_id (X := X) t
  map_comp f g := by
    ext t
    exact mapFact_comp f g t

/-- `facts` の射の作用は構成14.4 の入力と値の輸送である。 -/
theorem facts_map (f : X ⟶ Y) (t : EvaluationAtom X.model.obj) :
    (facts I).map f t = mapFact f t := rfl

/-- 構成14.4 の指定事実の宣言を照合する補題。部分操作の定義域と値グラフも
同じ宣言の対応に従う。 -/
theorem facts_label (f : X ⟶ Y) (t : EvaluationAtom X.model.obj) :
    Declaration.ofFact (P := Y.lang.P) ((facts I).map f t) =
      Declaration.renameNames (P := X.lang.P) (Q := Y.lang.P) f.lang.names f.lang.laws
        (Declaration.ofFact t) := by
  cases t <;> rfl

end SHIGURE.Transport.Exact.Native
