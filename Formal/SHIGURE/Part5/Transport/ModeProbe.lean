import Formal.SHIGURE.Part5.Transport.ModeRow

/-!
# 構成14.4　実現のテストにおける原始事実の添字

## Implementation notes

複製方式での Law は層で解釈し、テンソル方式では線形写像を比較する。
一つのテスト上で入力と値だけを読む際は、原始構造の署名への忘却を使う。
理論の圏とその上の実現は変更しない。特に同じ原始名への異なる理論対応を
忘却後に同一視しない。指定できる事実の宣言は第1章の ofFact の六種類に限る。
-/

open CategoryTheory
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.Probe

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]

/-- テストで読む原始構造の署名。 -/
def primitives (S : Signature.{u}) : PrimitivePresentation.{u} where
  signature := S
  laws := ⟨PEmpty,PEmpty.elim,PEmpty.elim⟩
  derived i := nomatch i

/-- 実現の事実を指定する原始宣言の族。 -/
abbrev Labels (a : Vocabulary I) :=
  ∀ j, {d : Declaration (primitives a.P.signature) //
    Declaration.renameNames (P := primitives a.P.signature) (Q := a.P) (.identity _) PEmpty.elim d = a.label j}

/-- 全ての実際の評価事実は原始宣言を持つ。 -/
def ofFact {P : PrimitivePresentation.{u}} {A : Structure P.signature} (x : EvaluationAtom A) :
    {d : Declaration (primitives P.signature) //
      Declaration.renameNames (P := primitives P.signature) (Q := P) (.identity _) PEmpty.elim d = Declaration.ofFact x} :=
  ⟨Declaration.ofFact (P := primitives P.signature) x,by cases x <;> rfl⟩

/-- 原始名と値構造、全ての指定添字を同一のまま用いる。 -/
def base (a : Base K) (l : Labels a.lang) : Base K where
  lang := ⟨primitives a.lang.P.signature,(fun i => nomatch i),a.lang.V,a.lang.embed,
    a.lang.coeff,a.lang.output,a.lang.typed,a.lang.Index,fun j => (l j).val⟩
  data := a.data
  fixed := a.fixed

variable {S T : Signature.{u}} (n : SignatureNames S T)

/-- 入出力に現れる sort は名前に沿って送られる。 -/
private theorem sorts {xs : List S.SortType} {ys : List T.SortType} (e : xs.map n.onSort = ys)
    {d : Declaration (primitives S)} (hd : d ∈ Declaration.sorts xs) :
    Declaration.renameNames (Q := primitives T) n PEmpty.elim d ∈ Declaration.sorts ys := by
  obtain ⟨s,h,rfl⟩ := hd
  subst ys
  exact Declaration.sort_mem_sorts (List.mem_map.mpr ⟨s,h,rfl⟩)

/-- arity 保存から原始構造の宣言支持が保たれる。 -/
theorem support (d t : Declaration (primitives S)) (h : t ∈ Declaration.dependsOn _ d) :
    Declaration.renameNames (Q := primitives T) n PEmpty.elim t ∈
      Declaration.dependsOn _ (Declaration.renameNames n PEmpty.elim d) := by
  cases d with
  | sort s => exact False.elim h
  | law l => exact nomatch l
  | relation r => exact sorts n (n.relInputs r) h
  | total f =>
    exact sorts n (xs := (S.totalArity f).output :: (S.totalArity f).inputs)
      (congrArg (fun a : Arity T.SortType => a.output :: a.inputs) (n.totalArity f)) h
  | quantity q =>
    exact sorts n (xs := (S.quantityArity q).output :: (S.quantityArity q).inputs)
      (congrArg (fun a : Arity T.SortType => a.output :: a.inputs) (n.quantityArity q)) h
  | partialOp p =>
    exact Or.inl (sorts n (xs := (S.partialArity p).output :: (S.partialArity p).inputs)
      (congrArg (fun a : Arity T.SortType => a.output :: a.inputs) (n.partialArity p))
      (Or.resolve_right h (fun a => a)))

/-- テスト用の原始名を元の宣言で比較してよい。 -/
private theorem injective {P : PrimitivePresentation.{u}} :
    Function.Injective (Declaration.renameNames (P := primitives P.signature) (Q := P)
      (.identity _) PEmpty.elim) := by
  intro x y
  cases x <;> cases y <;> simp [Declaration.renameNames, SignatureNames.identity]
  rename_i i _
  exact nomatch i

variable {a b : Base K} (l : Labels a.lang) (m : Labels b.lang)

/-- テストで見る原始情報の底射。 -/
def arrow (f : a ⟶ b) : base a l ⟶ base b m where
  lang := {
    names := f.lang.names
    values := f.lang.values
    include_values := f.lang.include_values
    coeff := f.lang.coeff
    output := f.lang.output
    laws := PEmpty.elim
    written := fun i => nomatch i
    derives := fun i => nomatch i.val
    support := support f.lang.names
    index := f.lang.index
    label := by
      intro j
      apply injective (P := b.lang.P)
      refine Eq.trans ?_ (m _).property.symm
      rw [← f.lang.label, ← (l j).property]
      change Declaration.renameNames (P := primitives b.lang.P.signature) (Q := b.lang.P)
        (.identity _) PEmpty.elim (Declaration.renameNames (P := primitives a.lang.P.signature)
          f.lang.names PEmpty.elim (l j).val) = _
      cases (l j).val <;> try rfl
      rename_i i
      exact nomatch i }
  w := f.w
  scalar := f.scalar

/-- 同じ許可圏の各理論から、テスト用の原始情報を取り出す関手。 -/
def functor (r : J ⥤ Base K) (l : ∀ a, Labels (r.obj a).lang) : J ⥤ Base K where
  obj a := base (r.obj a) (l a)
  map f := arrow _ _ (r.map f)
  map_id a := by
    rw [r.map_id]
    refine Base.Hom.ext ?_ (fun _ _ => HEq.rfl)
    change (arrow _ _ (𝟙 (r.obj a))).lang = Vocabulary.identity _
    unfold arrow Vocabulary.identity
    dsimp only
    congr 1
    funext i
    exact nomatch i
  map_comp f g := by
    rw [r.map_comp]
    refine Base.Hom.ext ?_ (fun _ _ => HEq.rfl)
    change (arrow _ _ (r.map f ≫ r.map g)).lang =
      Vocabulary.comp (arrow _ _ (r.map f)).lang (arrow _ _ (r.map g)).lang
    unfold arrow Vocabulary.comp
    dsimp only
    congr 1
    funext i
    exact nomatch i

/-- テスト用の署名から要求されるのは原始構造だけである。 -/
theorem structure_only (a : Base K) (l : Labels a.lang) (A : Structure a.lang.P.signature) :
    (base a l).lang.P.theory.Holds A := fun i => nomatch i.val

end SHIGURE.Transport.Exact.Probe
