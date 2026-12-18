import Formal.SHIGURE.Part3.SemanticChanges.TensorDerivationContexts
import Formal.SHIGURE.Part5.Transport.ModeTensor

/-!
# 構成14.4　テンソルの許可解釈を作る

## Implementation notes

テンソルの必須式には第7章の型付き代入と導出木を使う。
導出の存在は許可射の条件であり、代表の選び方は理論の圏の射に影響しない。
原始名による二段の代入を一段の代入と比較して関手性を導く。
-/

open CategoryTheory
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest

variable {k : Type u} [CommRing k] {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]

omit [CommRing k] in
/-- 原始名を続けて代入すると合成した名前の原始式になる。 -/
theorem names_comp {A B C : Signature.{u}} (n : SignatureNames A B) (m : SignatureNames B C) :
    (Substitution.ofNames (k := k) m).comp (.ofNames n) = .ofNames (m.comp n) := by
  refine subst_ext_pointwise ?_ ?_ ?_
  · rfl
  · intro f
    refine (comp_names_inner_total (.ofNames m) n f).trans ?_
    simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq, heq_cast_iff_heq]
    rfl
  · intro q
    refine (comp_names_inner_quantity (.ofNames m) n q).trans ?_
    simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq, heq_cast_iff_heq]
    rfl

/-- 導出の違いを忘れて同じ射を得る。 -/
theorem same {P Q : Presentation k} (i j : SemanticChanges.TensorTheory.Interpretation P Q)
    (h : i.toSubstitution = j.toSubstitution) : i.arrow = j.arrow := by
  apply Quotient.sound
  obtain ⟨s,pi⟩ := i
  obtain ⟨t,pj⟩ := j
  change s = t at h
  subst t
  exact ⟨⟨rfl, fun _ => ⟨.leaf .refl (equation _ _), .refl _⟩,
    fun _ => ⟨.leaf .refl (equation _ _), .refl _⟩⟩⟩

/-- 固定した署名に書かれたテンソル理論の必須式の族。 -/
structure Equations (k : Type u) (S : Signature.{u}) where
  fullDomain : FullDomainTensorSignature S
  /-- 構成14.4 で翻訳後の導出を要する必須式の名前。追加・導出を含む全名の中に埋め込む。 -/
  LawName : Type u
  /-- 各必須名に対応し、入出力の形が揃ったテンソル式の両辺を保持する。 -/
  law : LawName → TensorLaw k S

/-- 第7章のテンソル理論。 -/
def Equations.presentation {S : Signature.{u}} (L : Equations k S) : Presentation k :=
  ⟨S,L.fullDomain,L.LawName,L.law⟩

variable (r : J ⥤ Base K) (L : ∀ a, Equations k (r.obj a).lang.P.signature)

/-- 許可された全ての原始対応に課すテンソル式の導出可能性。 -/
abbrev Permitted :=
  ∀ {a b} (f : a ⟶ b) (i : (L a).LawName),
    Nonempty (Derives (L b).presentation
      ((Substitution.ofNames (r.map f).lang.names).expression ((L a).law i).left)
      ((Substitution.ofNames (r.map f).lang.names).expression ((L a).law i).right))

variable (d : Permitted r L)

/-- 導出を一度選んで原始対応を解釈する。 -/
def named {a b : J} (f : a ⟶ b) : SemanticChanges.TensorTheory.Interpretation (L a).presentation (L b).presentation where
  toSubstitution := .ofNames (r.map f).lang.names
  lawProof i := Classical.choice (d f i)

/-- 設定7.1 の許可圏からテンソル理論の圏への関手。 -/
def theories : J ⥤ Presentation k where
  obj a := (L a).presentation
  map f := (named r L d f).arrow
  map_id a := by
    apply same _ (SemanticChanges.TensorTheory.Interpretation.identity _)
    change Substitution.ofNames (r.map (𝟙 a)).lang.names = _
    rw [r.map_id]
    rfl
  map_comp {a b c} f g := by
    apply same _ ((named r L d g).comp (named r L d f))
    change Substitution.ofNames (r.map (f ≫ g)).lang.names =
      (Substitution.ofNames (r.map g).lang.names).comp (.ofNames (r.map f).lang.names)
    rw [r.map_comp, names_comp]
    rfl

end SHIGURE.Transport.Exact.TensorTest
