import Formal.SHIGURE.Part5.Transport.ModeDomain

/-!
# 構成14.4　指定部分加群の入力の再添字づけ

## Implementation notes

原始名での二段の入力変更を第1章の変数で比較する。テンソル積の
普遍性を使うため、純テンソルについての計算から部分加群全体の
引き戻しに適用できる線形写像の等式が得られる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {S T V : Signature.{u}}

/-- 入力文脈の等式で運ぶ操作を変数の引き戻しで表す。 -/
private theorem cast_tuple {J : Type u} {X : J → Type u} {Γ Δ : List J}
    (e : Γ = Δ) (xs : Assignment X Γ) :
    (e ▸ xs : Assignment X Δ) = xs.pull (Renaming.castContext e.symm) := by
  cases e
  rfl

/-- 恒等対応での入力変更は入力加群全体で恒等。 -/
theorem inputs_id (A : Diagrams k S) (Γ : List S.SortType) :
    (domainInputs (S := S) A.toTensorStructure id Γ Γ (List.map_id Γ)).toLinearMap =
      LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  let xs : Assignment (fun s => A.carrier s) Γ := ⟨fun i => x ⟨_,i⟩⟩
  refine (inputs_tuple (.identity S) A (List.map_id Γ) xs).trans ?_
  rw [cast_tuple]
  exact congrArg (tensorTuple A) (Assignment.mapSorts_id_pull xs)

/-- 一段の再添字づけを入力加群の線形写像として表す。 -/
abbrev input (n : SignatureNames S T) (A : Diagrams k T)
    {Γ : List S.SortType} {Δ : List T.SortType} (e : Γ.map n.onSort = Δ) :=
  (domainInputs A.toTensorStructure n.onSort Γ Δ e).toLinearMap

/-- 二段の変数の読み替えを合成での読み替えと同定する。 -/
private theorem tuple_comp (n : SignatureNames S T) (m : SignatureNames T V)
    (A : Diagrams k V) {Γ : List S.SortType} {Δ : List T.SortType} {Λ : List V.SortType}
    (e : Γ.map n.onSort = Δ) (d : Δ.map m.onSort = Λ)
    (h : Γ.map (m.comp n).onSort = Λ)
    (xs : Assignment (fun s => (A.carrier (m.onSort (n.onSort s)) : Type u)) Γ) :
    (d ▸ (e ▸ xs.mapSorts (X := fun s => (A.carrier (m.onSort s) : Type u))
      n.onSort : Assignment (fun s => (A.carrier (m.onSort s) : Type u)) Δ).mapSorts
      (X := fun s => (A.carrier s : Type u)) m.onSort : Assignment (fun s => A.carrier s) Λ) =
    (h ▸ xs.mapSorts (X := fun s => (A.carrier s : Type u)) (m.comp n).onSort) := by
  cases e
  cases d
  rw [cast_tuple h]
  exact (Assignment.mapSorts_comp_pull (Y := fun s => (A.carrier s : Type u))
    n.onSort m.onSort xs).symm

/-- 二段の再添字づけによる入力写像は合成の入力写像。 -/
theorem inputs_comp (n : SignatureNames S T) (m : SignatureNames T V)
    (A : Diagrams k V) {Γ : List S.SortType} {Δ : List T.SortType} {Λ : List V.SortType}
    (e : Γ.map n.onSort = Δ) (d : Δ.map m.onSort = Λ)
    (h : Γ.map (m.comp n).onSort = Λ) :
    (input m A d).comp (input n (domainStructure (ofNames m) A) e) = input (m.comp n) A h := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  let xs : Assignment (fun s => (A.carrier (m.onSort (n.onSort s)) : Type u)) Γ :=
    ⟨fun i => x ⟨_,i⟩⟩
  refine (congrArg (input m A d) (inputs_tuple n (domainStructure (ofNames m) A) e xs)).trans ?_
  exact (inputs_tuple m A d _).trans ((congrArg (tensorTuple A) (tuple_comp n m A e d h xs)).trans
    (inputs_tuple (m.comp n) A h xs).symm)

end SHIGURE.Transport.Exact.DomainTest
