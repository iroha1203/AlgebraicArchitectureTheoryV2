import Formal.SHIGURE.Part2.Quotient.TorsorDescent
import Formal.SHIGURE.Part2.Quotient.AffineTorsors
import Formal.SHIGURE.Part2.Schemes.FppfAlgebraDescent
import Formal.SHIGURE.Part2.Schemes.AffineSchemeAlgebraIso

/-! # Actual functions algebras of quotient descent data

The quotient arrows retain their native isomorphisms over each test
scheme. Taking functions on the inverse isomorphism gives a covariant
algebra functor. Affine pullback comparisons retain their actual
functions maps, which is the compatibility needed for algebra descent.

## Implementation notes

All comparison calculations take place in actual algebra categories
before restriction to the quasi-coherent full subcategories. The
algebra adjunction normalizes native scheme pullback comparisons.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u v

/-- Descent data in a fiberwise full subcategory are lifted over an
abstract pseudofunctor. Keeping the categories abstract prevents
native sheaf comparison definitions from entering the kernel calculation. -/
private def objectPropertyDescentData
    {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
    {T : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ T)
    (D : F.DescentData f) (property : ∀ i, P.prop (.mk (op (U i))) (D.obj i)) :
    P.fullsubcategory.DescentData f where
  obj i := ⟨D.obj i, property i⟩
  hom _ q _ _ p r hp hr := ObjectProperty.homMk (D.hom q p r hp hr)
  hom_self _ q _ p hp := by
    apply ObjectProperty.hom_ext
    exact D.hom_self q p hp
  hom_comp _ q _ _ _ p r s hp hr hs := by
    apply ObjectProperty.hom_ext
    exact D.hom_comp q p r s hp hr hs
  pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
    apply ObjectProperty.hom_ext
    change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := F) (D.hom q p r hp hr) g gp gr hgp hgr = D.hom q' gp gr
    exact D.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr

/-- The underlying torsor total scheme and every quotient arrow,
viewed over the actual test scheme rather than the coefficient base. -/
def quotientTotalOverTest {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) :
    QuotientObject action T ⥤ Over T where
  obj P := P.torsor.total
  map e := Over.homMk e.iso.iso.hom.left e.overTest
  map_id _ := by apply Over.OverMorphism.ext; rfl
  map_comp _ _ := by apply Over.OverMorphism.ext; rfl

/-- The inverse quotient isomorphism induces a covariant map of actual
functions algebras. This functor retains every local algebra map used
in the ordinary quotient descent datum. -/
def quotientTotalAlgebraFunctor {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) :
    QuotientObject action T ⥤ Under T.sheaf where
  obj P := SchemeDescent.directImageStructure P.torsor.total.hom
  map e := SchemeDescent.directImageStructureMap ((quotientTotalOverTest action T).map (inv e))
  map_id P := by
    rw [IsIso.inv_id, CategoryTheory.Functor.map_id]
    exact SchemeDescent.directImageStructureMap_id _
  map_comp e e' := by
    rw [IsIso.inv_comp, CategoryTheory.Functor.map_comp, SchemeDescent.directImageStructureMap_comp]

/-- The postcomposed slice map is constructed before specializing its
functions algebra, avoiding expansion of the large slice functor. -/
private def overPostcompMap {Z U A B : Scheme.{u}}
    (c : U ⟶ Z) {a : A ⟶ U} {b : B ⟶ U} (e : Over.mk a ⟶ Over.mk b) :
    Over.mk (a ≫ c) ⟶ Over.mk (b ≫ c) :=
  Over.homMk e.left (by
    change e.left ≫ (b ≫ c) = a ≫ c
    rw [← Category.assoc]
    exact congrArg (· ≫ c) e.w)

/-- Direct-image composition is natural on the actual functions maps.
The calculation is independent of the eventual quotient specialization. -/
private theorem directImage_comp_inv_naturality {Z U A B : Scheme.{u}}
    (c : U ⟶ Z) {a : A ⟶ U} {b : B ⟶ U} (e : Over.mk a ⟶ Over.mk b) :
    (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c b).inv ≫
        (SchemeDescent.pushforwardAlgebra c).map (SchemeDescent.directImageStructureMap e) =
      SchemeDescent.directImageStructureMap (overPostcompMap c e) ≫
        (SchemeDescent.QuasiCoherentAlgebra.directImageStructure_comp c a).inv := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext V
  change 𝟙 _ ≫ e.left.appLE _ _ _ = e.left.appLE _ _ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Actual affine pullback algebra comparisons are natural in a map
of the original schemes and its native pulled-back map. Both squares
are actual scheme pullbacks, and no algebra compatibility is an input. -/
theorem squareAlgebraIso_naturality
    {Z U A B A' B' : Scheme.{u}} {c : U ⟶ Z}
    {a : A ⟶ Z} {b : B ⟶ Z} {pa : A' ⟶ U} {pb : B' ⟶ U}
    {la : A' ⟶ A} {lb : B' ⟶ B}
    (sa : IsPullback la pa a c) (sb : IsPullback lb pb b c)
    [IsAffineHom a] [IsAffineHom b]
    (e : Over.mk a ⟶ Over.mk b) (e' : Over.mk pa ⟶ Over.mk pb)
    (comm : e'.left ≫ lb = la ≫ e.left) :
    (SchemeDescent.pullbackAlgebra c).map (SchemeDescent.directImageStructureMap e) ≫
        (SchemeDescent.squareAlgebraIso sa).hom =
      (SchemeDescent.squareAlgebraIso sb).hom ≫ SchemeDescent.directImageStructureMap e' := by
  apply ((SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    SchemeDescent.squareAlgebraIso_homEquiv, SchemeDescent.squareAlgebraIso_homEquiv]
  let lsa : Over.mk (pa ≫ c) ⟶ Over.mk a := Over.homMk la sa.w
  let lsb : Over.mk (pb ≫ c) ⟶ Over.mk b := Over.homMk lb sb.w
  have h : lsa ≫ e = overPostcompMap c e' ≫ lsb := by
    apply Over.OverMorphism.ext
    exact comm.symm
  change SchemeDescent.directImageStructureMap e ≫
      (SchemeDescent.directImageStructureMap lsa ≫ _) =
    (SchemeDescent.directImageStructureMap lsb ≫ _) ≫ _
  rw [← Category.assoc, ← SchemeDescent.directImageStructureMap_comp, h,
    SchemeDescent.directImageStructureMap_comp, Category.assoc,
    ← directImage_comp_inv_naturality, ← Category.assoc]

/-- The geometric square's algebra mate is its original map on
functions of every open subset of the original base. -/
private theorem squareAlgebraMap_app
    {Z U A A' : Scheme.{u}} {c : U ⟶ Z} {a : A ⟶ Z}
    {pa : A' ⟶ U} {la : A' ⟶ A} (sa : IsPullback la pa a c) (V : Z.Opens) :
    (SchemeDescent.squareAlgebraMap sa).right.val.app (op V) =
      la.appLE (a ⁻¹ᵁ V) (pa ⁻¹ᵁ (c ⁻¹ᵁ V)) (by
        rw [← Scheme.Hom.comp_preimage la a, sa.w, Scheme.Hom.comp_preimage pa c]) := by
  change la.appLE _ _ _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The original functions mates compose on pasted actual pullback
squares. This is proved before imposing any affineness hypothesis. -/
theorem squareAlgebraMap_paste_horiz
    {Z U V A A' A'' : Scheme.{u}} {c : U ⟶ Z} {d : V ⟶ U}
    {a : A ⟶ Z} {pa : A' ⟶ U} {pb : A'' ⟶ V}
    {la : A' ⟶ A} {lb : A'' ⟶ A'}
    (sa : IsPullback la pa a c) (sb : IsPullback lb pb pa d) :
    SchemeDescent.squareAlgebraMap (sb.paste_horiz sa) =
      SchemeDescent.squareAlgebraMap sa ≫
        (SchemeDescent.pushforwardAlgebra c).map (SchemeDescent.squareAlgebraMap sb) ≫
        (SchemeDescent.pushforwardAlgebraComp c d).hom.app (SchemeDescent.directImageStructure pb) := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext W
  change (SchemeDescent.squareAlgebraMap (sb.paste_horiz sa)).right.val.app W =
    (SchemeDescent.squareAlgebraMap sa).right.val.app W ≫
      (SchemeDescent.squareAlgebraMap sb).right.val.app (op (c ⁻¹ᵁ W.unop)) ≫ 𝟙 _
  rw [Category.comp_id, squareAlgebraMap_app, squareAlgebraMap_app, squareAlgebraMap_app]
  exact (Scheme.Hom.appLE_comp_appLE lb la _ _ _ _ _).symm

/-- The fixed algebra composition comparison is normalized by the
composition of its two actual algebra adjunctions. -/
private theorem algebraComp_inv_homEquiv
    {Z U V : Scheme.{u}} (c : U ⟶ Z) (d : V ⟶ U)
    (A : Under Z.sheaf) (B : Under V.sheaf)
    (m : (SchemeDescent.pullbackAlgebra d).obj
      ((SchemeDescent.pullbackAlgebra c).obj A) ⟶ B) :
    (SchemeDescent.pullbackAlgebraAdjunction (d ≫ c)).homEquiv A B
        ((SchemeDescent.pullbackAlgebraComp c d).inv.app A ≫ m) =
      ((SchemeDescent.pullbackAlgebraAdjunction c).comp
        (SchemeDescent.pullbackAlgebraAdjunction d)).homEquiv A B m ≫
        (SchemeDescent.pushforwardAlgebraComp c d).hom.app B := by
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc,
    SchemeDescent.pullbackAlgebraComp_inv_unit, Category.assoc,
    ← (SchemeDescent.pushforwardAlgebraComp c d).hom.naturality,
    ← Category.assoc, ← Adjunction.homEquiv_unit]

/-- Algebra pullback comparisons compose on pasted native scheme
pullbacks, with the original algebra composition comparison. -/
theorem squareAlgebraIso_paste_horiz
    {Z U V A A' A'' : Scheme.{u}} {c : U ⟶ Z} {d : V ⟶ U}
    {a : A ⟶ Z} {pa : A' ⟶ U} {pb : A'' ⟶ V}
    {la : A' ⟶ A} {lb : A'' ⟶ A'}
    (sa : IsPullback la pa a c) (sb : IsPullback lb pb pa d) [IsAffineHom a] :
    letI : IsAffineHom pa := MorphismProperty.of_isPullback sa inferInstance
    (SchemeDescent.pullbackAlgebra d).map (SchemeDescent.squareAlgebraIso sa).hom ≫
        (SchemeDescent.squareAlgebraIso sb).hom =
      (SchemeDescent.pullbackAlgebraComp c d).hom.app (SchemeDescent.directImageStructure a) ≫
        (SchemeDescent.squareAlgebraIso (sb.paste_horiz sa)).hom := by
  letI : IsAffineHom pa := MorphismProperty.of_isPullback sa inferInstance
  apply (cancel_epi ((SchemeDescent.pullbackAlgebraComp c d).inv.app
    (SchemeDescent.directImageStructure a))).1
  simp only [Iso.inv_hom_id_app_assoc]
  apply ((SchemeDescent.pullbackAlgebraAdjunction (d ≫ c)).homEquiv _ _).injective
  rw [algebraComp_inv_homEquiv, Adjunction.comp_homEquiv]
  change (SchemeDescent.pullbackAlgebraAdjunction c).homEquiv _ _
      ((SchemeDescent.pullbackAlgebraAdjunction d).homEquiv _ _
        ((SchemeDescent.pullbackAlgebra d).map (SchemeDescent.squareAlgebraIso sa).hom ≫
          (SchemeDescent.squareAlgebraIso sb).hom)) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left, SchemeDescent.squareAlgebraIso_homEquiv,
    Adjunction.homEquiv_naturality_right, SchemeDescent.squareAlgebraIso_homEquiv]
  exact (squareAlgebraMap_paste_horiz sa sb).symm.trans
    (SchemeDescent.squareAlgebraIso_homEquiv (sb.paste_horiz sa)).symm

/-- Functions of the actual pullback torsor total space are the
pullback of its functions algebra when its projection is affine. -/
def quotientAlgebraPullbackIso
    {S U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action U)
    [IsAffineHom P.torsor.total.hom] (p : V ⟶ U) :
    (SchemeDescent.pullbackAlgebra p).obj
      (SchemeDescent.directImageStructure P.torsor.total.hom) ≅
        SchemeDescent.directImageStructure (P.baseChange p).torsor.total.hom :=
  SchemeDescent.squareAlgebraIso (IsPullback.of_hasPullback P.torsor.total.hom p)

/-- The original functions-algebra pullback comparison is natural in
every quotient isomorphism, including its actual inverse map. -/
theorem quotientAlgebraPullbackIso_naturality
    {S U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {P Q : QuotientObject action U}
    [IsAffineHom P.torsor.total.hom] [IsAffineHom Q.torsor.total.hom]
    (e : P ⟶ Q) (p : V ⟶ U) :
    (SchemeDescent.pullbackAlgebra p).map ((quotientTotalAlgebraFunctor action U).map e) ≫
        (quotientAlgebraPullbackIso Q p).hom =
      (quotientAlgebraPullbackIso P p).hom ≫
        (quotientTotalAlgebraFunctor action V).map (e.baseChange p) := by
  have hinv : (inv e).baseChange p = inv (e.baseChange p) :=
    (quotientPullback action p).map_inv e
  have h := squareAlgebraIso_naturality
    (IsPullback.of_hasPullback Q.torsor.total.hom p)
    (IsPullback.of_hasPullback P.torsor.total.hom p)
    ((quotientTotalOverTest action U).map (inv e))
    ((quotientTotalOverTest action V).map ((inv e).baseChange p))
    ((inv e).baseChange_fst p)
  rw [hinv] at h
  exact h

/-- The native quotient composition comparison carries the iterated
functions pullback isomorphism to the single functions pullback
isomorphism. This is proved from pasted actual pullback squares. -/
theorem quotientAlgebraPullbackIso_comp
    {S U V W : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (P : QuotientObject action U)
    [IsAffineHom P.torsor.total.hom] (p : V ⟶ U) (g : W ⟶ V) :
    letI : IsAffineHom (P.baseChange p).torsor.total.hom :=
      MorphismProperty.pullback_snd P.torsor.total.hom p inferInstance
    (SchemeDescent.pullbackAlgebra g).map (quotientAlgebraPullbackIso P p).hom ≫
        (quotientAlgebraPullbackIso (P.baseChange p) g).hom ≫
        (quotientTotalAlgebraFunctor action W).map (quotientPullbackCompComponent P p g) =
      (SchemeDescent.pullbackAlgebraComp p g).hom.app
          (SchemeDescent.directImageStructure P.torsor.total.hom) ≫
        (quotientAlgebraPullbackIso P (g ≫ p)).hom := by
  letI : IsAffineHom (P.baseChange p).torsor.total.hom :=
    MorphismProperty.pullback_snd P.torsor.total.hom p inferInstance
  let sa := IsPullback.of_hasPullback P.torsor.total.hom p
  let sb := IsPullback.of_hasPullback (pullback.snd P.torsor.total.hom p) g
  let e := quotientPullbackCompComponent P p g
  let K : Over.mk (pullback.snd (pullback.snd P.torsor.total.hom p) g) ⟶
      Over.mk (pullback.snd P.torsor.total.hom (g ≫ p)) :=
    Over.homMk e.iso.iso.hom.left e.overTest
  have hn := squareAlgebraIso_naturality (sb.paste_horiz sa)
    (IsPullback.of_hasPullback P.torsor.total.hom (g ≫ p))
    (𝟙 (Over.mk P.torsor.total.hom)) K (by
      change e.iso.iso.hom.left ≫ pullback.fst P.torsor.total.hom (g ≫ p) =
        (pullback.fst (pullback.snd P.torsor.total.hom p) g ≫
          pullback.fst P.torsor.total.hom p) ≫ 𝟙 _
      rw [Category.comp_id]
      exact quotientPullbackCompComponent_fst P p g)
  rw [SchemeDescent.directImageStructureMap_id, CategoryTheory.Functor.map_id,
    Category.id_comp] at hn
  have hi : (quotientTotalAlgebraFunctor action W).map (inv e) =
      SchemeDescent.directImageStructureMap K := by
    dsimp only [quotientTotalAlgebraFunctor]
    rw [IsIso.inv_inv]
    rfl
  have hc : SchemeDescent.directImageStructureMap K ≫
      (quotientTotalAlgebraFunctor action W).map e = 𝟙 _ := by
    rw [← hi, ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hs := squareAlgebraIso_paste_horiz sa sb
  change (SchemeDescent.pullbackAlgebra g).map (quotientAlgebraPullbackIso P p).hom ≫
      (quotientAlgebraPullbackIso (P.baseChange p) g).hom = _ at hs
  rw [← Category.assoc, hs, Category.assoc, hn, Category.assoc, hc, Category.comp_id]
  rfl

/-- The functions of a native affine projection are an actual
quasi-coherent algebra, using affine reconstruction and its comparison. -/
private theorem directImage_quasiCoherent_of_affine
    {U V : Scheme.{u}} (p : V ⟶ U) [IsAffineHom p] :
    SchemeDescent.IsQuasiCoherentSheafAlgebra (SchemeDescent.directImageStructure p) :=
  SchemeDescent.IsQuasiCoherentModule.ofIso
    ((SchemeDescent.algebraUnderlyingFunctor U).mapIso
      (SchemeDescent.QuasiCoherentAlgebra.ofAffineAlgebraSheafIso p))
    (SchemeDescent.QuasiCoherentAlgebra.ofAffine p).algebraSheaf_quasiCoherent

/-- Each affine local quotient total space supplies its original
quasi-coherent functions algebra. The affine hypotheses here are local
geometric hypotheses; actual torsor trivializations produce them on
an fppf refinement. -/
def quotientLocalAlgebra
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom) (i : cover.I₀) :
    SchemeDescent.quasiCoherentSheafAlgebrasPseudofunctor.obj (.mk (op (cover.X i))) := by
  letI := affine i
  exact ⟨SchemeDescent.directImageStructure (D.obj i).torsor.total.hom,
    directImage_quasiCoherent_of_affine _⟩

/-- The actual scheme isomorphism in a quotient overlap gives an
ordinary algebra overlap map by pullback and inverse functions. -/
def quotientAlgebraTransition
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom)
    {V : Scheme.{u}} (q : V ⟶ T) {i j : cover.I₀}
    (p : V ⟶ cover.X i) (r : V ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (SchemeDescent.pullbackAlgebra p).obj (quotientLocalAlgebra action cover D affine i).obj ⟶
      (SchemeDescent.pullbackAlgebra r).obj (quotientLocalAlgebra action cover D affine j).obj := by
  letI := affine i
  letI := affine j
  exact (quotientAlgebraPullbackIso (D.obj i) p).hom ≫
    (quotientTotalAlgebraFunctor action V).map (D.hom q p r hp hr) ≫
      (quotientAlgebraPullbackIso (D.obj j) r).inv

/-- The identity quotient overlap induces the identity algebra map. -/
theorem quotientAlgebraTransition_self
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom)
    {V : Scheme.{u}} (q : V ⟶ T) {i : cover.I₀}
    (p : V ⟶ cover.X i) (hp : p ≫ cover.f i = q) :
    quotientAlgebraTransition action cover D affine q p p hp hp = 𝟙 _ := by
  letI := affine i
  dsimp only [quotientAlgebraTransition]
  rw [D.hom_self q p hp]
  change (quotientAlgebraPullbackIso (D.obj i) p).hom ≫
    (quotientTotalAlgebraFunctor action V).map (𝟙 ((D.obj i).baseChange p)) ≫
      (quotientAlgebraPullbackIso (D.obj i) p).inv = 𝟙 _
  rw [(quotientTotalAlgebraFunctor action V).map_id]
  change (quotientAlgebraPullbackIso (D.obj i) p).hom ≫
    𝟙 (SchemeDescent.directImageStructure ((D.obj i).baseChange p).torsor.total.hom) ≫
      (quotientAlgebraPullbackIso (D.obj i) p).inv = 𝟙 _
  rw [Category.id_comp, Iso.hom_inv_id]

/-- The original quotient cocycle induces the ordinary algebra
cocycle, retaining all three actual scheme overlap maps. -/
theorem quotientAlgebraTransition_comp
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom)
    {V : Scheme.{u}} (q : V ⟶ T) {i j k : cover.I₀}
    (p : V ⟶ cover.X i) (r : V ⟶ cover.X j) (s : V ⟶ cover.X k)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (hs : s ≫ cover.f k = q) :
    quotientAlgebraTransition action cover D affine q p r hp hr ≫
        quotientAlgebraTransition action cover D affine q r s hr hs =
      quotientAlgebraTransition action cover D affine q p s hp hs := by
  letI := affine i
  letI := affine j
  letI := affine k
  dsimp only [quotientAlgebraTransition]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, D.hom_comp q p r s hp hr hs]

/-- The comparison calculation is performed over independent
categories before native scheme and algebra comparisons are substituted. -/
private theorem algebraTransition_pull_comparison
    {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {A B AP BP : C} (ip : A ≅ AP) (ir : B ≅ BP)
    {A' B' APP BPP APG BPG : E}
    (cp : F.obj A ≅ A') (cr : F.obj B ≅ B')
    (jp : F.obj AP ≅ APP) (jr : F.obj BP ≅ BPP)
    (kp : APP ≅ APG) (kr : BPP ≅ BPG)
    (ipg : A' ≅ APG) (irg : B' ≅ BPG)
    (e : AP ⟶ BP) (eg : APP ⟶ BPP)
    (hp : F.map ip.hom ≫ jp.hom ≫ kp.hom = cp.hom ≫ ipg.hom)
    (hr : F.map ir.hom ≫ jr.hom ≫ kr.hom = cr.hom ≫ irg.hom)
    (naturality : F.map e ≫ jr.hom = jp.hom ≫ eg) :
    cp.inv ≫ F.map (ip.hom ≫ e ≫ ir.inv) ≫ cr.hom =
      ipg.hom ≫ kp.inv ≫ eg ≫ kr.hom ≫ irg.inv := by
  apply (cancel_epi cp.hom).1
  apply (cancel_mono irg.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc cp.hom ipg.hom, ← hp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc jp.hom eg, ← naturality, ← hr]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]

/-- The pseudofunctor acts on an arrow by its original native quotient
base change. This helper leaves its action data opaque downstream. -/
private theorem quotientPF_map_hom
    {S T U : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {P Q : QuotientObject action T}
    (e : P ⟶ Q) (g : U ⟶ T) :
    ((quotientPseudofunctor action).map g.op.toLoc).toFunctor.map e = e.baseChange g := rfl

/-- Applying functions to a quotient pullback comparison retains the
actual inverse and forward native composition comparisons. -/
theorem quotientAlgebraMap_pullHom
    {S T U V W : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {P : QuotientObject action U}
    {Q : QuotientObject action V} {p : T ⟶ U} {r : T ⟶ V}
    (e : P.baseChange p ⟶ Q.baseChange r) (g : W ⟶ T) :
    (quotientTotalAlgebraFunctor action W).map
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientPseudofunctor action)
          e g (g ≫ p) (g ≫ r) rfl rfl) =
      (quotientTotalAlgebraFunctor action W).map (inv (quotientPullbackCompComponent P p g)) ≫
        (quotientTotalAlgebraFunctor action W).map (e.baseChange g) ≫
        (quotientTotalAlgebraFunctor action W).map (quotientPullbackCompComponent Q r g) := by
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  simp only [op_comp, Quiver.Hom.comp_toLoc]
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rw [quotientPF_map_hom]
  change (quotientTotalAlgebraFunctor action W).map
      (inv (quotientPullbackCompComponent P p g) ≫ e.baseChange g ≫
        quotientPullbackCompComponent Q r g) = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- Quotient overlap functions commute with further algebra pullback.
The local affine hypotheses are geometric and are supplied on actual
torsor trivializations; no algebra descent compatibility is assumed. -/
theorem quotientAlgebraTransition_pull
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom)
    {U V : Scheme.{u}} (g : U ⟶ V) (q : V ⟶ T) {i j : cover.I₀}
    (p : V ⟶ cover.X i) (r : V ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (SchemeDescent.pullbackAlgebraComp p g).inv.app (quotientLocalAlgebra action cover D affine i).obj ≫
        (SchemeDescent.pullbackAlgebra g).map (quotientAlgebraTransition action cover D affine q p r hp hr) ≫
        (SchemeDescent.pullbackAlgebraComp r g).hom.app (quotientLocalAlgebra action cover D affine j).obj =
      quotientAlgebraTransition action cover D affine (g ≫ q) (g ≫ p) (g ≫ r)
        (by rw [Category.assoc, hp]) (by rw [Category.assoc, hr]) := by
  letI := affine i
  letI := affine j
  letI : IsAffineHom ((D.obj i).baseChange p).torsor.total.hom :=
    MorphismProperty.pullback_snd (D.obj i).torsor.total.hom p inferInstance
  letI : IsAffineHom ((D.obj j).baseChange r).torsor.total.hom :=
    MorphismProperty.pullback_snd (D.obj j).torsor.total.hom r inferInstance
  dsimp only [quotientAlgebraTransition]
  rw [← D.pullHom_hom g q (g ≫ q) rfl p r hp hr (g ≫ p) (g ≫ r) rfl rfl,
    quotientAlgebraMap_pullHom]
  exact algebraTransition_pull_comparison (SchemeDescent.pullbackAlgebra g)
    (quotientAlgebraPullbackIso (D.obj i) p) (quotientAlgebraPullbackIso (D.obj j) r)
    ((SchemeDescent.pullbackAlgebraComp p g).app _) ((SchemeDescent.pullbackAlgebraComp r g).app _)
    (quotientAlgebraPullbackIso ((D.obj i).baseChange p) g)
    (quotientAlgebraPullbackIso ((D.obj j).baseChange r) g)
    ((quotientTotalAlgebraFunctor action U).mapIso (asIso (quotientPullbackCompComponent (D.obj i) p g)))
    ((quotientTotalAlgebraFunctor action U).mapIso (asIso (quotientPullbackCompComponent (D.obj j) r g)))
    (quotientAlgebraPullbackIso (D.obj i) (g ≫ p))
    (quotientAlgebraPullbackIso (D.obj j) (g ≫ r))
    ((quotientTotalAlgebraFunctor action V).map (D.hom q p r hp hr))
    ((quotientTotalAlgebraFunctor action U).map ((D.hom q p r hp hr).baseChange g))
    (quotientAlgebraPullbackIso_comp action (D.obj i) p g)
    (quotientAlgebraPullbackIso_comp action (D.obj j) r g)
    (quotientAlgebraPullbackIso_naturality action
      (P := (D.obj i).baseChange p) (Q := (D.obj j).baseChange r) (D.hom q p r hp hr) g)

/-- Ordinary actual algebra descent data of affine local quotient
total spaces. Its pullback compatibility is proved from the native
quotient pullbacks, and is not supplied as a further input. -/
def quotientSheafAlgebraDescentData
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom) :
    SchemeDescent.sheafAlgebrasPseudofunctor.DescentData cover.f where
  obj i := SchemeDescent.directImageStructure (D.obj i).torsor.total.hom
  hom _ q _ _ p r hp hr := quotientAlgebraTransition action cover D affine q p r hp hr
  hom_self _ q _ p hp := quotientAlgebraTransition_self action cover D affine q p hp
  hom_comp _ q _ _ _ p r s hp hr hs := quotientAlgebraTransition_comp action cover D affine q p r s hp hr hs
  pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
    subst q'
    subst gp
    subst gr
    dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    simp only [op_comp, Quiver.Hom.comp_toLoc]
    rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
    exact quotientAlgebraTransition_pull action cover D affine g q p r hp hr

/-- Restrict the constructed actual algebra datum to quasi-coherent
fibers using the abstract full-subcategory construction. All local
quasi-coherence is generated from actual affine total projections. -/
def quotientAlgebraDescentData
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom) :
    SchemeDescent.FppfAlgebraDescentData cover := by
  letI : SchemeDescent.quasiCoherentSheafAlgebrasProperty.IsClosedUnderMapObj :=
    ⟨fun qc f => qc.pullback f.as.unop⟩
  exact objectPropertyDescentData SchemeDescent.sheafAlgebrasPseudofunctor
    SchemeDescent.quasiCoherentSheafAlgebrasProperty cover.f
    (quotientSheafAlgebraDescentData action cover D affine)
    (fun i => by letI := affine i; exact directImage_quasiCoherent_of_affine _)

/-- The quasi-coherent overlap retains the constructed original map
of functions; inclusion into all algebra sheaves changes no arrow. -/
theorem quotientAlgebraDescentData_hom
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (affine : ∀ i, IsAffineHom (D.obj i).torsor.total.hom)
    {V : Scheme.{u}} (q : V ⟶ T) {i j : cover.I₀}
    (p : V ⟶ cover.X i) (r : V ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    ((quotientAlgebraDescentData action cover D affine).hom q p r hp hr).hom =
      quotientAlgebraTransition action cover D affine q p r hp hr := rfl

/-- The actual torsor trivializations produce a local affine covering
family for every member of the original quotient descent datum. -/
def quotientAffineLocalCover
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] (i : cover.I₀) :
    SchemeDescent.FppfCover.{u,u} (cover.X i) :=
  ((D.obj i).torsor.exists_fppfCover_affine_pullbacks).choose

/-- Every projection over the chosen actual local cover is affine,
as proved directly from its actual equivariant torsor trivialization. -/
theorem quotientAffineLocalCover_affine
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] (i : cover.I₀)
    (j : (quotientAffineLocalCover action cover D i).I₀) :
    IsAffineHom (pullback.snd (D.obj i).torsor.total.hom
      ((quotientAffineLocalCover action cover D i).f j)) :=
  ((D.obj i).torsor.exists_fppfCover_affine_pullbacks).choose_spec j

/-- Refining the original quotient cover by the actual torsor
trivializations retains an fppf cover of the original test scheme. -/
def quotientAffineRefinementCover
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] : SchemeDescent.FppfCover.{u,max u v} T := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun U => inferInstanceAs (LocallyOfFinitePresentation (𝟙 U)) }
  exact cover.bind (quotientAffineLocalCover action cover D)

/-- The refined datum is obtained by the native descent pull-functor
along the actual refinement maps, keeping the original coefficient
base and every original quotient overlap comparison. -/
def quotientAffineRefinementData
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] :
    (quotientPseudofunctor action).DescentData (quotientAffineRefinementCover action cover D).f :=
  Pseudofunctor.DescentData.pullFunctorObj (F := quotientPseudofunctor action)
    (p := 𝟙 T) (α := fun i => i.1)
    (p' := fun i => (quotientAffineLocalCover action cover D i.1).f i.2)
    (fun _ => (Category.comp_id _).symm) D

/-- Affineness of every refined local total space is generated from
the affine acting group. No affine-total-space assumption is added to
the original quotient datum. -/
theorem quotientAffineRefinementData_affine
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] (i : (quotientAffineRefinementCover action cover D).I₀) :
    IsAffineHom ((quotientAffineRefinementData action cover D).obj i).torsor.total.hom :=
  quotientAffineLocalCover_affine action cover D i.1 i.2

/-- The original quotient datum under an affine group generates its
ordinary quasi-coherent algebra datum on the actual refinement. All
local affine hypotheses of the algebra construction are discharged. -/
def quotientAffineAlgebraDescentData
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] :
    SchemeDescent.FppfAlgebraDescentData (quotientAffineRefinementCover action cover D) :=
  quotientAlgebraDescentData action (quotientAffineRefinementCover action cover D)
    (quotientAffineRefinementData action cover D)
    (quotientAffineRefinementData_affine action cover D)

/-- The actual global total scheme is constructed from the given
quotient datum using effective algebra descent and relative Spec.
Its remaining torsor action and map are supplied by geometric gluing. -/
def quotientDescendedTotal
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] : SchemeDescent.QuasiCoherentAlgebra T :=
  affineTotalOfAlgebraDatum (quotientAffineRefinementCover action cover D)
    (quotientAffineAlgebraDescentData action cover D)

/-- The actual pullback of the constructed global total space
recovers every local total scheme of the actual torsor refinement.
No local recovery isomorphism is an input to this construction. -/
def quotientDescendedTotal_localIso
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] (i : (quotientAffineRefinementCover action cover D).I₀) :
    Over.mk ((quotientAffineRefinementData action cover D).obj i).torsor.total.hom ≅
      Over.mk (pullback.snd (quotientDescendedTotal action cover D).projection
        ((quotientAffineRefinementCover action cover D).f i)) := by
  letI := quotientAffineRefinementData_affine action cover D i
  exact affineTotalOfAlgebraDatum_localSchemeIso
    (quotientAffineRefinementCover action cover D)
    (quotientAffineAlgebraDescentData action cover D) i
    ((quotientAffineRefinementData action cover D).obj i).torsor.total.hom (Iso.refl _)

/-- The original algebra coordinate of each recovered local total
scheme is the actual effective-descent counit. -/
def quotientDescendedTotal_localAlgebraIso
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] (i : (quotientAffineRefinementCover action cover D).I₀) :
    SchemeDescent.directImageStructure
      (pullback.snd (quotientDescendedTotal action cover D).projection
        ((quotientAffineRefinementCover action cover D).f i)) ≅
      SchemeDescent.directImageStructure
        ((quotientAffineRefinementData action cover D).obj i).torsor.total.hom :=
  affineTotalOfAlgebraDatum_localAlgebraIso (quotientAffineRefinementCover action cover D)
    (quotientAffineAlgebraDescentData action cover D) i

/-- The recovered actual scheme isomorphism pulls functions back by
the original effective algebra counit, retaining its provenance. -/
theorem quotientDescendedTotal_localIso_coordinate
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    [IsAffineHom G.X.hom] (i : (quotientAffineRefinementCover action cover D).I₀) :
    SchemeDescent.directImageStructureMap (quotientDescendedTotal_localIso action cover D i).hom =
      (quotientDescendedTotal_localAlgebraIso action cover D i).hom := by
  letI := quotientAffineRefinementData_affine action cover D i
  simpa only [Category.comp_id] using affineTotalOfAlgebraDatum_localSchemeIso_coordinate
    (quotientAffineRefinementCover action cover D)
    (quotientAffineAlgebraDescentData action cover D) i
    ((quotientAffineRefinementData action cover D).obj i).torsor.total.hom (Iso.refl _)

end

end SHIGURE.StackGeometry
