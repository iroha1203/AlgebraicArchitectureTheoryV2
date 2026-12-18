import Formal.SHIGURE.Part5.Transport.FlatValues

/-!
# 第14章 §14.6　平坦変更による制限と合成の保存

Implementation notes. 命題14.15 の一意な降下を各段の値に使う。
中間の部分加群をテンソル積のまま扱うと次の部分操作の定義域が一致しないため、
`imageEquiv` によって実際の像に移し、そこで制限と合成を比較する。
-/

noncomputable section
namespace SHIGURE.LinearDomain
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] {M N P : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  (S : Type u) [CommRing S] [Algebra R S] (U : Submodule R M)

/-- 命題14.16 の制限に使う包含は、像を取るだけなので平坦性を要しない。 -/
theorem baseChange_le_of_le {W : Submodule R M} (h : W ≤ U) :
    W.baseChange S ≤ U.baseChange S := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span]
  apply Submodule.span_mono
  exact Submodule.map_mono (f := TensorProduct.mk R S M 1) h

variable [Module.Flat R S]

/-- 命題14.16 の平坦性の下で、命題14.15 が一意に定める像上の値写像。 -/
def flatValue (f : U →ₗ[R] N) : U.baseChange S →ₗ[S] S ⊗[R] N :=
  (existsUnique_value S U f).exists.choose

/-- 命題14.16 の標準同型を介した `flatValue` の計算式。 -/
theorem flatValue_imageEquiv (f : U →ₗ[R] N) (x : S ⊗[R] U) :
    flatValue S U f (imageEquiv S U x) = f.baseChange S x :=
  (existsUnique_value S U f).exists.choose_spec x

/-- 命題14.16。平坦変更後の値と原始線形写像の合成はテンソルの関手性に従う。 -/
theorem flatValue_comp (f : U →ₗ[R] N) (g : N →ₗ[R] P) :
    flatValue S U (g.comp f) = (g.baseChange S).comp (flatValue S U f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (imageEquiv S U).surjective x
  simp only [flatValue_imageEquiv, LinearMap.baseChange_comp, LinearMap.comp_apply]

/-- 命題14.16 の包含写像に対する `flatValue` は像の包含そのもの。 -/
theorem flatValue_subtype :
    flatValue S U U.subtype = (U.baseChange S).subtype := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (imageEquiv S U).surjective x
  rw [flatValue_imageEquiv]
  exact (imageEquiv_apply S U y).symm

/-- 命題14.16。任意の部分加群への原始線形写像の制限は平坦変更と可換。 -/
theorem flatValue_domRestrict (f : M →ₗ[R] N) :
    flatValue S U (f.domRestrict U) = (f.baseChange S).domRestrict (U.baseChange S) := by
  change flatValue S U (f.comp U.subtype) = (f.baseChange S).comp (U.baseChange S).subtype
  rw [flatValue_comp, flatValue_subtype]

variable (V : Submodule R N)

/-- 命題14.16 の合成で中間値を `V` に取ったとき、像への比較は周囲加群での値を保つ。 -/
theorem flatValue_codRestrict_apply (f : U →ₗ[R] N) (hf : ∀ x, f x ∈ V) (x : U.baseChange S) :
    (imageEquiv S V (flatValue S U (f.codRestrict V hf) x)).val = flatValue S U f x := by
  rw [imageEquiv_apply, ← LinearMap.comp_apply, ← flatValue_comp,
    LinearMap.subtype_comp_codRestrict]

/-- 命題14.16。合成の定義条件から、平坦変更後の中間値が次の像定義域に入る。 -/
theorem flatValue_mem_baseChange (f : U →ₗ[R] N) (hf : ∀ x, f x ∈ V) (x : U.baseChange S) :
    flatValue S U f x ∈ V.baseChange S := by
  rw [← flatValue_codRestrict_apply S U V f hf x]
  exact (imageEquiv S V (flatValue S U (f.codRestrict V hf) x)).property

/-- 命題14.16。次の定義域 `V` に値を持つ部分操作と `V` 上の部分操作を合成すると、
平坦変更後の値は各段の像上での値写像の合成になる。 -/
theorem flatValue_comp_codRestrict (f : U →ₗ[R] N) (hf : ∀ x, f x ∈ V) (g : V →ₗ[R] P) :
    flatValue S U (g.comp (f.codRestrict V hf)) =
      (flatValue S V g).comp
        ((flatValue S U f).codRestrict (V.baseChange S) (flatValue_mem_baseChange S U V f hf)) := by
  rw [flatValue_comp]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← flatValue_imageEquiv S V g]
  apply congrArg (flatValue S V g)
  exact Subtype.ext (flatValue_codRestrict_apply S U V f hf x)

/-- 命題14.16。既に合成した任意の部分操作も、さらに小さい部分加群へ制限できる。 -/
theorem flatValue_comp_inclusion {W : Submodule R M} (h : W ≤ U) (f : U →ₗ[R] N) :
    flatValue S W (f.comp (Submodule.inclusion h)) =
      (flatValue S U f).comp (Submodule.inclusion (baseChange_le_of_le S U h)) := by
  have hw : ∀ x : W, W.subtype x ∈ U := fun x => h x.property
  change flatValue S W (f.comp (W.subtype.codRestrict U hw)) = _
  rw [flatValue_comp_codRestrict]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  apply congrArg (flatValue S U f)
  exact Subtype.ext (DFunLike.congr_fun (flatValue_subtype S W) x)

end SHIGURE.LinearDomain
