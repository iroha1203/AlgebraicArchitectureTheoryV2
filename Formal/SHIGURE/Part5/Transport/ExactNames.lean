import Formal.SHIGURE.Part5.Transport.ExactLaws
import Formal.SHIGURE.Part1.FixedModels

/-!
# 構成14.4　原始宣言、支持、値の署名

## Implementation notes

観測は第2章の観測付きモデルの表示と同様に、値 sort への原始写像として扱う。
観測した入力の添字と宣言名を分離し、同じ宣言を複数の入力で読めるようにする。
係数を含む等式も値 sort の定数と演算を使う正の式として書く。外部の係数等式を
状態署名だけに射影すると結論が真に置き換わるため、その射影は受け取らない。
Law の導出可能性と宣言支持の包含は命題である。外部の報告元はここに含めない。
-/

universe u
namespace SHIGURE.Transport.Exact
open CategoryTheory

/-- 一つの係数環で固定する sort の添字を I とする。値対象の演算も宣言に含める。 -/
structure Vocabulary (I : Type u) where
  /-- 原始宣言と Law の表示。 -/
  P : PrimitivePresentation.{u}
  /-- 値 sort を含む署名で、全ての結論が正の式に展開されている。 -/
  expanded (i : P.laws.LawName) : P.coefficientWriting i = none
  /-- 値の演算と定数の署名。 -/
  V : Signature.{u}
  /-- 値の宣言を元の署名に含める。 -/
  embed : Subsignature V P.signature
  /-- 固定係数 sort の指定。 -/
  coeff : I → V.SortType
  /-- 観測と量の値域。 -/
  output : P.signature.Quantity → V.SortType
  /-- 量は指定した値 sort に着地する。 -/
  typed (q : P.signature.Quantity) :
    embed.val.onSort (output q) = (P.signature.quantityArity q).output
  /-- 報告の重複を除いた Atom 事実の添字。 -/
  Index : Type u
  /-- 各事実が読む宣言。 -/
  label : Index → Declaration P

namespace Vocabulary
variable {I : Type u} {a b c : Vocabulary I}

/-- 表示の正の式は元の宣言の結論そのものである。 -/
theorem conclusion (a : Vocabulary I) (i : a.P.laws.LawName) :
    a.P.declaredConclusion i = .native (a.P.laws.statement i).conclusion := by
  rw [PrimitivePresentation.declaredConclusion, a.expanded]

/-- 同種の宣言間の型付き対応。必須 Law に限り翻訳後の導出を要求する。 -/
structure Hom (a b : Vocabulary I) where
  /-- 状態、操作、関係、部分操作、量の名前。 -/
  names : SignatureNames a.P.signature b.P.signature
  /-- 値の宣言の名前。 -/
  values : SignatureNames a.V b.V
  /-- 値の原始宣言の対応は同じ署名上の対応と整合する。 -/
  include_values : names.comp a.embed.val = b.embed.val.comp values
  /-- 固定係数の名前は変えない。 -/
  coeff (i : I) : values.onSort (a.coeff i) = b.coeff i
  /-- 量の出力の対応。 -/
  output (q : a.P.signature.Quantity) : values.onSort (a.output q) = b.output (names.onQuantity q)
  /-- Law の名前の対応。 -/
  laws : a.P.laws.LawName → b.P.laws.LawName
  /-- 文脈、入力、結論を同じ名前で送る。 -/
  written (i : a.P.laws.LawName) :
    names.law (a.P.laws.statement i) = b.P.laws.statement (laws i)
  /-- 必須 Law が相手側から導出される。 -/
  derives (i : a.P.theory.LawName) :
    Nonempty (Derivation b.P.theory (names.law (a.P.theory.law i)).input
      (names.law (a.P.theory.law i)).conclusion)
  /-- 宣言支持の包含。 -/
  support (d t : Declaration a.P) : t ∈ Declaration.dependsOn a.P d →
    Declaration.renameNames names laws t ∈
      Declaration.dependsOn b.P (Declaration.renameNames names laws d)
  /-- 観測された事実の添字の対応。 -/
  index : a.Index → b.Index
  /-- 事実を読み取る宣言を保つ。 -/
  label (j : a.Index) : Declaration.renameNames names laws (a.label j) = b.label (index j)

/-- 宣言ごとの恒等対応。 -/
theorem rename_id {P : PrimitivePresentation.{u}} (d : Declaration P) :
    Declaration.renameNames (Q := P) (.identity _) id d = d := by cases d <;> rfl

/-- 宣言ごとの逐次対応。 -/
theorem rename_comp (f : Hom a b) (g : Hom b c) (d : Declaration a.P) :
    Declaration.renameNames (Q := c.P) (g.names.comp f.names) (g.laws ∘ f.laws) d =
    Declaration.renameNames (P := b.P) (Q := c.P) g.names g.laws
      (Declaration.renameNames f.names f.laws d) := by cases d <;> rfl

/-- 恒等対応では必須 Law 自身を使う。 -/
def identity (a : Vocabulary I) : Hom a a where
  names := .identity _
  values := .identity _
  include_values := rfl
  coeff _ := rfl
  output _ := rfl
  laws := id
  written i := identity_law _
  derives i := by rw [identity_law]; exact ⟨.required i⟩
  support d t h := by simpa only [rename_id] using h
  index := id
  label j := rename_id _

/-- 合成時には二つの導出可能性の証明からだけ代入を行う。 -/
def comp (f : Hom a b) (g : Hom b c) : Hom a c where
  names := g.names.comp f.names
  values := g.values.comp f.values
  include_values := by
    change g.names.comp (f.names.comp a.embed.val) = _
    rw [f.include_values]
    change (g.names.comp b.embed.val).comp f.values = _
    rw [g.include_values]
    rfl
  coeff i := (congrArg g.values.onSort (f.coeff i)).trans (g.coeff i)
  output q := (congrArg g.values.onSort (f.output q)).trans (g.output _)
  laws := g.laws ∘ f.laws
  written i := by rw [comp_law, f.written, g.written]; rfl
  derives i := derives_comp (S := a.P.theory) (T := b.P.theory) (U := c.P.theory)
    g.names f.names g.derives f.derives i
  support d t h := by
    rw [rename_comp, rename_comp]
    exact g.support _ _ (f.support _ _ h)
  index := g.index ∘ f.index
  label j := by rw [rename_comp, f.label, g.label]; rfl

/-- 構成14.4 の値写像を与える前の宣言対応の圏。 -/
instance : Category (Vocabulary I) where
  Hom := Hom
  id := identity
  comp := comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc f g h := by cases f; cases g; cases h; rfl

end Vocabulary
end SHIGURE.Transport.Exact
