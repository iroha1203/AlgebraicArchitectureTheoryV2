import Formal.SHIGURE.Part5.Transport.CompleteEndpointRoute
import Formal.SHIGURE.Part5.Transport.CompleteRaw

/-!
# 系14.10a　各文脈での解族同値の正方形

## Implementation notes

宣言制限または係数変更の元の作用と意味圏上の交換同型を指定する。
記録については各端の逆対応で縦作用を作る。意味射の比較を選んだ端点で読み、
その固定対象の同定を伴う二つの経路の自然同型を導く。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
universe i₂ k₂ i₃ k₃
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {B : Type i'} [Category.{k'} B]
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A) (F : A ≌ B)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E E' : Type m} (t : Formula (RecordEndpointFiber Φ p a) E)
    (l : Evaluation.Layout.{_,_,m,m} t) (j : E ≃ E') (V : Test E)
variable {R' : RuleData.{u,v} S} [Groupoid.{w} (R'.Data S.outputType)]
    (D : Coordinates R') (K : Rules.{u,v,w,z} R' W)
    (Q' : ∀ i, Test (R'.Data i)) (hQ' : ∀ i, (Q' i).holds = K.Q i)
    {A' : Type i₂} [Category.{k₂} A'] {B' : Type i₃} [Category.{k₃} B']
    (Ψ : AdmissibleGroupoid R' K.Q ⥤ ChangeGroupoid A') (G : A' ≌ B')
    (b : ModelGroupoid A') {E₂ E₃ : Type m} (s : Formula (RecordEndpointFiber Ψ p b) E₂)
    (l' : Evaluation.Layout.{_,_,m,m} s) (j' : E₂ ≃ E₃) (V' : Test E₂)
    (r : Reading H K) (f : A ⥤ A') (κ : r.admitted ⋙ Ψ ≅ Φ ⋙ mapChanges f)
    (α : f.core.obj a ≅ b) (u : E → E₂)
    {g : B ⥤ B'} (σ : f ⋙ G.functor ≅ F.functor ⋙ g)

/-- 目標の縦作用を記録へ射影すると、全ての比較で生記録の制限と一致する。 -/
theorem down_raw {x y : AdmissibleGroupoid C.target (C.rules H Q hQ).Q} (m : x ⟶ y) :
    ((C.undo H Q hQ ⋙ r.admitted ⋙ (D.reading K Q' hQ').admitted).map m).hom =
      (C.verticalRaw D r.raw).map m.hom := rfl

/-- 同じ縦作用の対象写像は各型の共役の出力成分である。 -/
theorem down_data (x : AdmissibleGroupoid C.target (C.rules H Q hQ).Q) :
    ((C.undo H Q hQ ⋙ r.admitted ⋙ (D.reading K Q' hQ').admitted).obj x).obj =
      (C.vertical D r.θ).onData _ x.obj := rfl

/-- 元の文脈の縦作用。固定対象は像との同一視を選んでよい。 -/
def original : Route (Reading.atEnd Φ p a t V.holds) (Reading.atEnd Ψ p b s V'.holds) :=
  ⟨r.admitted,f.core,r.endpoint f κ p,α,u⟩

/-- 構成14.4 による二つの横辺は、宣言制限・係数変更と標準比較を介して可換。
両端の横辺は source_route と target_route により系の解族関手そのものである。 -/
def contextIso (hf : (original H Φ p a t V K Ψ b s V' r f κ α u).Valid) :=
  letI := C.lift_equivalence H Q hQ Φ F p a t V
  letI := D.lift_equivalence K Q' hQ' Ψ G p b s V'
  Reindex.solutionIso
    (X := Reading.atEnd Φ p a t V.holds) (Y := Reading.atEnd Ψ p b s V'.holds)
    (C.undoIso H Q hQ) F.functor.core (D.undoIso K Q' hQ') G.functor.core j j'
    (original H Φ p a t V K Ψ b s V' r f κ α u) (L := g.core) σ.core l l' V V' hf rfl rfl

end Coordinates
end SHIGURE.Transport.Solution.Complete
