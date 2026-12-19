import Formal.SHIGURE.Part5.Geometry.EtaleGerm
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# 補題D.1　小 étale site の被覆と幾何点

## Implementation notes

補題D.1 の基底変更の証明で使う被覆判定を、mathlib の被覆篩について示す。
各スキーム点の剰余体の代数閉包を取ることで、その点を通る幾何点を同じ宇宙に構成する。
このため一つの巨大な代数閉体を固定する必要がない。
保守性には局所全単射による層の同型判定を使う。係数環と加群の宇宙が異なる場合も扱うため、
忘却関手をアーベル群の圏を経由して分解し、filtered 余極限の保存を示す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section
universe u

namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}}

/-- 補題D.1 の被覆判定の補助。小 site の各射が étale であることは、
その始域・終域の構造射の étale 性から従う。 -/
theorem etale_left {U V : B.Etale} (f : V ⟶ U) :
    Etale ((Scheme.Etale.forget B).map f).left := by
  apply MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _
    (overBase U).hom U.prop
  rw [Over.w]
  exact V.prop

/-- 補題D.1 の被覆判定の補助。任意のスキーム点に対し、
本文の幾何点の体を剰余体の代数閉包として構成する。 -/
theorem exists_geometricPoint (X : Scheme.{u}) (p : X) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (a : Spec (.of Ω) ⟶ X)
      (t : Spec (.of Ω)), a t = p := by
  have extension (K : Type u) [Field K] :
      ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω),
        Nonempty (CommRingCat.of K ⟶ CommRingCat.of Ω) :=
    ⟨AlgebraicClosure K, inferInstance, inferInstance,
      ⟨CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))⟩⟩
  obtain ⟨Ω, _, _, ⟨a⟩⟩ := extension (X.residueField p)
  refine ⟨Ω, inferInstance, inferInstance, Spec.map a ≫ X.fromSpecResidueField p,
    IsLocalRing.closedPoint Ω, ?_⟩
  rw [Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply (X := X) p ((Spec.map a) (IsLocalRing.closedPoint Ω))

/-- 補題D.1 の被覆判定を台空間上の全射性に帰着する API。
射の étale 性は `etale_left` で解消する。 -/
theorem mem_smallEtaleTopology_of_surjective {U : B.Etale} (R : Sieve U)
    (h : ∀ p : (overBase U).left, ∃ (V : B.Etale) (f : V ⟶ U) (q : (overBase V).left),
      R f ∧ ((Scheme.Etale.forget B).map f).left q = p) :
    R ∈ B.smallEtaleTopology U := by
  change R ∈ B.smallGrothendieckTopology (P := @Etale) U
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology,
    Scheme.mem_toGrothendieck_smallPretopology]
  intro p
  obtain ⟨V, f, q, hf, eq⟩ := h p
  exact ⟨V, f, q, hf, etale_left f, eq⟩

/-- 補題D.1 の基底変更に使う被覆判定。本文の代数閉体上の幾何点をすべて調べる。
順方向は `point` の被覆公理、逆方向は剰余体の代数閉包で検査する。 -/
theorem mem_smallEtaleTopology_iff {U : B.Etale} (R : Sieve U) :
    R ∈ B.smallEtaleTopology U ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B)
        (y : (lifts x).obj U), ∃ (V : B.Etale) (f : V ⟶ U) (_ : R f)
          (z : (lifts x).obj V), (lifts x).map f z = y := by
  constructor
  · intro h Ω _ _ x y
    exact (point x).jointly_surjective R h y
  intro h
  apply mem_smallEtaleTopology_of_surjective R
  intro p
  obtain ⟨Ω, _, _, a, t, ht⟩ := exists_geometricPoint _ p
  let x := a ≫ (overBase U).hom
  obtain ⟨V, f, hf, z, hz⟩ := h Ω x (liftTo x U a rfl)
  refine ⟨V, f, arrow x z t, hf, ?_⟩
  have e : arrow x z ≫ ((Scheme.Etale.forget B).map f).left = a := congrArg (arrow x) hz
  change (arrow x z ≫ ((Scheme.Etale.forget B).map f).left) t = p
  rw [e, ht]

variable {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
  [HasColimitsOfSize.{u+1, u+1} A]
  [PreservesFilteredColimitsOfSize.{u+1, u+1} (forget A)]

/-- 補題D.1 の局所全射性の補助。二つの近傍から来た芽の等号を共通細分に降ろす。
加群の忘却関手は filtered 余極限を保存するので、集合での等号判定を使える。 -/
theorem exists_refinement_of_germ_eq (Φ : GrothendieckTopology.Point.{u+1} B.smallEtaleTopology)
    {F : B.Etaleᵒᵖ ⥤ A} {U V : B.Etale} (y : Φ.fiber.obj U) (z : Φ.fiber.obj V)
    (s : ToType (F.obj (op U))) (t : ToType (F.obj (op V)))
    (e : Φ.toPresheafFiber U y F s = Φ.toPresheafFiber V z F t) :
    ∃ (W : B.Etale) (f : W ⟶ U) (g : W ⟶ V) (w : Φ.fiber.obj W),
      Φ.fiber.map f w = y ∧ Φ.fiber.map g w = z ∧ F.map f.op s = F.map g.op t := by
  obtain ⟨⟨W, w⟩, ⟨f, hf⟩, ⟨g, hg⟩, h⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitOfPreserves (forget A)
        (colimit.isColimit ((CategoryOfElements.π Φ.fiber).op ⋙ F)))
      (i := op ⟨U, y⟩) (j := op ⟨V, z⟩) (xi := s) (xj := t)).mp e
  exact ⟨W, f, g, w, hf, hg, h⟩

/-- 補題D.1 の基底変更に使う局所単射性。仮定は全幾何点での茎の単射性であり、
各点で切断が一致する近傍を集めて被覆を得る。 -/
theorem isLocallyInjective_of_stalk {F G : B.Etaleᵒᵖ ⥤ A} (φ : F ⟶ G)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B),
      Function.Injective ((point x).presheafFiber.map φ)) :
    Presheaf.IsLocallyInjective B.smallEtaleTopology φ where
  equalizerSieve_mem {U} s t e := by
    apply (mem_smallEtaleTopology_iff _).mpr
    intro Ω _ _ x y
    have eq : (point x).toPresheafFiber U.unop y F s =
        (point x).toPresheafFiber U.unop y F t := by
      apply h Ω x
      rw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply,
        GrothendieckTopology.Point.toPresheafFiber_naturality_apply, e]
    obtain ⟨V, f, z, hz, he⟩ := ((point x).toPresheafFiber_eq_iff' _ _ _ _).mp eq
    exact ⟨V, f, he, z, hz⟩

/-- 補題D.1 の基底変更に使う局所全射性。仮定は全幾何点での茎の全射性であり、
原像の代表を近傍上に取り、切断の等号を共通細分に降ろす。 -/
theorem isLocallySurjective_of_stalk {F G : B.Etaleᵒᵖ ⥤ A} (φ : F ⟶ G)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B),
      Function.Surjective ((point x).presheafFiber.map φ)) :
    Presheaf.IsLocallySurjective B.smallEtaleTopology φ where
  imageSieve_mem {U} s := by
    apply (mem_smallEtaleTopology_iff _).mpr
    intro Ω _ _ x y
    obtain ⟨a, ha⟩ := h Ω x ((point x).toPresheafFiber U y G s)
    obtain ⟨V, z, t, rfl⟩ := (point x).toPresheafFiber_jointly_surjective a
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply] at ha
    obtain ⟨W, f, g, w, hf, _, he⟩ :=
      exists_refinement_of_germ_eq (point x) y z s (φ.app _ t) ha.symm
    refine ⟨W, f, ⟨F.map g.op t, ?_⟩, w, hf⟩
    exact (NatTrans.naturality_apply φ g.op t).trans he.symm

/-- 補題D.1 の基底変更で用いる保守性。具体圏の忘却関手が同型を反映し、
層と filtered 余極限を保つ場合、全幾何点の茎での同型性から層射の同型性が従う。
診断係数の加群圏への適用は `isIso_iff_stalk`。 -/
theorem isIso_iff_sheafFiber [(forget A).ReflectsIsomorphisms]
    [B.smallEtaleTopology.HasSheafCompose (forget A)]
    {F G : Sheaf B.smallEtaleTopology A} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B),
      IsIso ((point x).sheafFiber.map φ) := by
  constructor
  · intro _ Ω _ _ x
    infer_instance
  intro h
  apply (Sheaf.isLocallyBijective_iff_isIso φ).mp
  constructor
  · apply isLocallyInjective_of_stalk φ.val
    intro Ω _ _ x
    haveI := h Ω x
    exact (ConcreteCategory.bijective_of_isIso ((point x).sheafFiber.map φ)).1
  · apply isLocallySurjective_of_stalk φ.val
    intro Ω _ _ x
    haveI := h Ω x
    exact (ConcreteCategory.bijective_of_isIso ((point x).sheafFiber.map φ)).2

/-- 補題D.1 の茎で使う余極限の保存。係数環の宇宙を制限せず、
加群からアーベル群、アーベル群から集合への忘却関手の保存性を合成する。 -/
theorem forget_preservesFilteredColimits (Λ : Type*) [Ring Λ] :
    PreservesFilteredColimits (forget (ModuleCat.{u} Λ)) :=
  letI : PreservesColimitsOfSize.{u, u} (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{u, _, u, u} Λ
  comp_preservesFilteredColimits (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat)
    (forget AddCommGrpCat)

/-- 補題D.1 の基底変更の同型判定。本文の任意の診断係数環について、
加群層の同型性を代数閉体上の全幾何点の茎で検査できる。 -/
theorem isIso_iff_stalk {Λ : Type*} [Ring Λ]
    {F G : Sheaf B.smallEtaleTopology (ModuleCat.{u+1} Λ)} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B),
      IsIso ((point x).presheafFiber.map φ.val) :=
  letI : PreservesFilteredColimits (forget (ModuleCat.{u+1} Λ)) :=
    forget_preservesFilteredColimits Λ
  isIso_iff_sheafFiber φ

end SHIGURE.SmallEtale
