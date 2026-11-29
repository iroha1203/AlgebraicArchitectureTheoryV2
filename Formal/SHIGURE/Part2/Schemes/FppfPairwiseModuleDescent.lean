import Formal.SHIGURE.Part2.Schemes.FppfDescentData
import Formal.SHIGURE.Part2.Schemes.DescentComparisons

/-! # Descent from the original double and triple overlaps

The input consists of chart objects, their isomorphisms on the actual double
pullbacks, the diagonal unit, and the cocycle on the actual middle triple
pullback. All comparisons on arbitrary test objects are constructed by pulling
back these original maps. The proof is given for a pseudofunctor before its
specialization to quasi-coherent modules on an fppf covering family.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite
universe t u v a b

section Geometry
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- The ordinary middle triple overlap of charts `i`, `j`, and `k`. -/
abbrev pairwiseTriple (i j k : ι) :=
  pullback (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k))

/-- The first chart projection of the middle triple overlap. -/
def pairwiseTripleFirst (i j k : ι) : pairwiseTriple f i j k ⟶ U i :=
  pullback.fst _ _ ≫ pullback.fst (f i) (f j)

/-- The middle chart projection of the middle triple overlap. -/
def pairwiseTripleMiddle (i j k : ι) : pairwiseTriple f i j k ⟶ U j :=
  pullback.fst _ _ ≫ pullback.snd (f i) (f j)

/-- The last chart projection of the middle triple overlap. -/
def pairwiseTripleLast (i j k : ι) : pairwiseTriple f i j k ⟶ U k :=
  pullback.snd _ _ ≫ pullback.snd (f j) (f k)

/-- The right double-overlap projection has the same middle chart map. -/
theorem pairwiseTriple_middle_eq (i j k : ι) :
    pullback.snd (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)) ≫
        pullback.fst (f j) (f k) = pairwiseTripleMiddle f i j k :=
  pullback.condition.symm

/-- The outer chart projections of the triple overlap lie over the same base map. -/
theorem pairwiseTriple_base_eq (i j k : ι) :
    pairwiseTripleFirst f i j k ≫ f i = pairwiseTripleLast f i j k ≫ f k := by
  dsimp only [pairwiseTripleFirst, pairwiseTripleLast]
  rw [Category.assoc, pullback.condition (f := f i) (g := f j),
    ← Category.assoc, pullback.condition (f := pullback.snd (f i) (f j))
      (g := pullback.fst (f j) (f k)),
    Category.assoc, pullback.condition (f := f j) (g := f k)]
  simp only [Category.assoc]

/-- The actual map from the middle triple overlap to the outer double overlap. -/
def pairwiseTripleOuter (i j k : ι) : pairwiseTriple f i j k ⟶ pullback (f i) (f k) :=
  pullback.lift (pairwiseTripleFirst f i j k) (pairwiseTripleLast f i j k)
    (pairwiseTriple_base_eq f i j k)

/-- An arbitrary compatible test triple maps to the original middle triple overlap. -/
def pairwiseTripleLift {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    Y ⟶ pairwiseTriple f i j k :=
  pullback.lift (pullback.lift a b (ha.trans hb.symm))
    (pullback.lift b c (hb.trans hc.symm)) (by simp only [pullback.lift_snd, pullback.lift_fst])

/-- The left pair projection of the actual test triple is its original pair lift. -/
theorem pairwiseTripleLift_fst {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    pairwiseTripleLift f q a b c ha hb hc ≫
        pullback.fst (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)) =
      pullback.lift a b (ha.trans hb.symm) := pullback.lift_fst _ _ _

/-- The right pair projection of the actual test triple is its original pair lift. -/
theorem pairwiseTripleLift_snd {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    pairwiseTripleLift f q a b c ha hb hc ≫
        pullback.snd (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)) =
      pullback.lift b c (hb.trans hc.symm) := pullback.lift_snd _ _ _

/-- The actual triple lift recovers its first chart arrow. -/
theorem pairwiseTripleLift_first {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    pairwiseTripleLift f q a b c ha hb hc ≫ pairwiseTripleFirst f i j k = a := by
  rw [pairwiseTripleFirst, ← Category.assoc, pairwiseTripleLift_fst, pullback.lift_fst]

/-- The actual triple lift recovers its middle chart arrow. -/
theorem pairwiseTripleLift_middle {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    pairwiseTripleLift f q a b c ha hb hc ≫ pairwiseTripleMiddle f i j k = b := by
  rw [pairwiseTripleMiddle, ← Category.assoc, pairwiseTripleLift_fst, pullback.lift_snd]

/-- The actual triple lift recovers its last chart arrow. -/
theorem pairwiseTripleLift_last {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    pairwiseTripleLift f q a b c ha hb hc ≫ pairwiseTripleLast f i j k = c := by
  rw [pairwiseTripleLast, ← Category.assoc, pairwiseTripleLift_snd, pullback.lift_snd]

/-- The outer pair projection of the actual test triple is its original pair lift. -/
theorem pairwiseTripleLift_outer {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    pairwiseTripleLift f q a b c ha hb hc ≫ pairwiseTripleOuter f i j k =
      pullback.lift a c (ha.trans hc.symm) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pairwiseTripleOuter, pullback.lift_fst,
      pairwiseTripleLift_first, pullback.lift_fst]
  · rw [Category.assoc, pairwiseTripleOuter, pullback.lift_snd,
      pairwiseTripleLift_last, pullback.lift_snd]

end Geometry

section PullHom
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}

/-- Pulling an identity through the native composition comparisons gives an identity. -/
private theorem pairwise_pullHom_identity {A Y Z : C} {M : F.obj (.mk (op A))}
    {p : Y ⟶ A} (g : Z ⟶ Y) (gp : Z ⟶ A) (hgp : g ≫ p = gp) :
    pullHom (𝟙 ((F.map p.op.toLoc).toFunctor.obj M)) g gp gp hgp hgp = 𝟙 _ := by
  let e := (Cat.Hom.toNatIso (F.mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc
    (congrArg (fun k => k.op.toLoc) hgp))).app M
  change e.hom ≫ (F.map g.op.toLoc).toFunctor.map (𝟙 _) ≫ e.inv = 𝟙 _
  rw [CategoryTheory.Functor.map_id (F.map g.op.toLoc).toFunctor]
  exact (congrArg (e.hom ≫ ·) (Category.id_comp e.inv)).trans e.hom_inv_id

/-- Pulling composable arrows through the native comparisons preserves composition. -/
private theorem pairwise_pullHom_comp {A B D Y Z : C}
    {M : F.obj (.mk (op A))} {N : F.obj (.mk (op B))} {L : F.obj (.mk (op D))}
    {p : Y ⟶ A} {q : Y ⟶ B} {r : Y ⟶ D}
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    (n : (F.map q.op.toLoc).toFunctor.obj N ⟶ (F.map r.op.toLoc).toFunctor.obj L)
    (g : Z ⟶ Y) (gp : Z ⟶ A) (gq : Z ⟶ B) (gr : Z ⟶ D)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) (hr : g ≫ r = gr) :
    pullHom (m ≫ n) g gp gr hp hr =
      pullHom m g gp gq hp hq ≫ pullHom n g gq gr hq hr := by
  simp only [pullHom, Functor.map_comp, Category.assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

/-- Equality of the actual test map identifies its two native pullback comparisons. -/
private theorem pairwise_pullHom_congr {A B Y Z : C}
    {M : F.obj (.mk (op A))} {N : F.obj (.mk (op B))}
    {p : Y ⟶ A} {q : Y ⟶ B}
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    {g g' : Z ⟶ Y} (h : g = g') (gp : Z ⟶ A) (gq : Z ⟶ B)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq)
    (hp' : g' ≫ p = gp) (hq' : g' ≫ q = gq) :
    pullHom m g gp gq hp hq = pullHom m g' gp gq hp' hq' := by
  subst g'
  rfl

end PullHom

/-- Ordinary pairwise descent data: the only coherence inputs are the diagonal
unit and the cocycle on the original geometric middle triple overlap. -/
structure PairwiseDescentData {C : Type u} [Category.{v} C] [HasPullbacks C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
    {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X) where
  /-- The original chart objects. -/
  obj (i : ι) : F.obj (.mk (op (U i)))
  /-- The original isomorphisms on the actual double overlaps. -/
  overlap (i j : ι) :
    (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.obj (obj i) ≅
      (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.obj (obj j)
  /-- The diagonal pullback of the original self-overlap is the identity. -/
  unit (i : ι) :
    pullHom (overlap i i).hom (pullback.lift (𝟙 (U i)) (𝟙 (U i)) (by simp))
      (𝟙 (U i)) (𝟙 (U i)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) = 𝟙 _
  /-- The original overlap maps compose on the actual middle triple overlap. -/
  cocycle (i j k : ι) :
    pullHom (overlap i j).hom
        (pullback.fst (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleFirst f i j k) (pairwiseTripleMiddle f i j k) rfl rfl ≫
      pullHom (overlap j k).hom
        (pullback.snd (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleMiddle f i j k) (pairwiseTripleLast f i j k)
        (pairwiseTriple_middle_eq f i j k) rfl =
      pullHom (overlap i k).hom (pairwiseTripleOuter f i j k)
        (pairwiseTripleFirst f i j k) (pairwiseTripleLast f i j k)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

namespace PairwiseDescentData
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  (D : PairwiseDescentData F f)

/-- The comparison on an arbitrary test is pulled from the original actual pair. -/
def hom {Y : C} (q : Y ⟶ X) {i j : ι} (a : Y ⟶ U i) (b : Y ⟶ U j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (F.map a.op.toLoc).toFunctor.obj (D.obj i) ⟶
      (F.map b.op.toLoc).toFunctor.obj (D.obj j) :=
  pullHom (D.overlap i j).hom (pullback.lift a b (ha.trans hb.symm)) a b
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- Pullback of the constructed test comparison is the comparison of the pulled test. -/
theorem hom_pullHom {Y Y' : C} (g : Y' ⟶ Y) (q : Y ⟶ X) (q' : Y' ⟶ X)
    {i j : ι} (a : Y ⟶ U i) (b : Y ⟶ U j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (a' : Y' ⟶ U i) (b' : Y' ⟶ U j)
    (ha' : a' ≫ f i = q') (hb' : b' ≫ f j = q')
    (hga : g ≫ a = a') (hgb : g ≫ b = b') :
    pullHom (D.hom q a b ha hb) g a' b' hga hgb = D.hom q' a' b' ha' hb' := by
  let l := pullback.lift a b (ha.trans hb.symm)
  let l' := pullback.lift a' b' (ha'.trans hb'.symm)
  have hl : g ≫ l = l' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hga, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, hgb, pullback.lift_snd]
  exact (pullHom_pullHom (D.overlap i j).hom l a b g a' b'
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hga hgb).trans
      (pairwise_pullHom_congr (D.overlap i j).hom hl a' b' _ _
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))

/-- The original diagonal unit gives the identity comparison on every ordinary test. -/
theorem hom_self {Y : C} (q : Y ⟶ X) {i : ι} (a : Y ⟶ U i) (ha : a ≫ f i = q) :
    D.hom q a a ha ha = 𝟙 _ := by
  let δ : U i ⟶ pullback (f i) (f i) := pullback.lift (𝟙 _) (𝟙 _) (by simp)
  let l := pullback.lift a a (ha.trans ha.symm)
  have hl : a ≫ δ = l := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]
  have hu := congrArg (fun m => pullHom m a a a (Category.comp_id a) (Category.comp_id a))
    (D.unit i)
  have hu' := hu.trans (pairwise_pullHom_identity (F := F) (M := D.obj i)
    (p := 𝟙 (U i)) a a (Category.comp_id a))
  have hp := pullHom_pullHom (D.overlap i i).hom δ (𝟙 _) (𝟙 _) a a a
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (Category.comp_id a) (Category.comp_id a)
  have ht := pairwise_pullHom_congr (D.overlap i i).hom hl a a
    (by rw [Category.assoc, pullback.lift_fst, Category.comp_id])
    (by rw [Category.assoc, pullback.lift_snd, Category.comp_id])
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  exact ht.symm.trans (hp.symm.trans hu')

/-- The original middle-triple cocycle gives composition on every ordinary test. -/
theorem hom_comp {Y : C} (q : Y ⟶ X) {i j k : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (c : Y ⟶ U k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    D.hom q a b ha hb ≫ D.hom q b c hb hc = D.hom q a c ha hc := by
  let d := pairwiseTripleLift f q a b c ha hb hc
  have hda := pairwiseTripleLift_first f q a b c ha hb hc
  have hdb := pairwiseTripleLift_middle f q a b c ha hb hc
  have hdc := pairwiseTripleLift_last f q a b c ha hb hc
  let t12 := pullHom (D.overlap i j).hom
    (pullback.fst (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
    (pairwiseTripleFirst f i j k) (pairwiseTripleMiddle f i j k) rfl rfl
  let t23 := pullHom (D.overlap j k).hom
    (pullback.snd (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
    (pairwiseTripleMiddle f i j k) (pairwiseTripleLast f i j k)
    (pairwiseTriple_middle_eq f i j k) rfl
  let t13 := pullHom (D.overlap i k).hom (pairwiseTripleOuter f i j k)
    (pairwiseTripleFirst f i j k) (pairwiseTripleLast f i j k)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have h12 : pullHom t12 d a b hda hdb = D.hom q a b ha hb :=
    (pullHom_pullHom (D.overlap i j).hom _ _ _ d a b rfl rfl hda hdb).trans
      (pairwise_pullHom_congr (D.overlap i j).hom
        (pairwiseTripleLift_fst f q a b c ha hb hc) a b _ _
          (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  have h23 : pullHom t23 d b c hdb hdc = D.hom q b c hb hc :=
    (pullHom_pullHom (D.overlap j k).hom _ _ _ d b c
      (pairwiseTriple_middle_eq f i j k) rfl hdb hdc).trans
      (pairwise_pullHom_congr (D.overlap j k).hom
        (pairwiseTripleLift_snd f q a b c ha hb hc) b c _ _
          (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  have h13 : pullHom t13 d a c hda hdc = D.hom q a c ha hc :=
    (pullHom_pullHom (D.overlap i k).hom _ _ _ d a c
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hda hdc).trans
      (pairwise_pullHom_congr (D.overlap i k).hom
        (pairwiseTripleLift_outer f q a b c ha hb hc) a c _ _
          (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  have ht := congrArg (fun m => pullHom m d a c hda hdc) (D.cocycle i j k)
  calc
    _ = pullHom t12 d a b hda hdb ≫ pullHom t23 d b c hdb hdc :=
      congrArg₂ (· ≫ ·) h12.symm h23.symm
    _ = pullHom (t12 ≫ t23) d a c hda hdc :=
      (pairwise_pullHom_comp t12 t23 d a b c hda hdb hdc).symm
    _ = pullHom t13 d a c hda hdc := ht
    _ = _ := h13

/-- The original double-overlap maps and ordinary unit/cocycle generate all
test-object comparisons and their full descent compatibility. -/
def toDescentData : F.DescentData f where
  obj := D.obj
  hom _ q _ _ a b ha hb := D.hom q a b ha hb
  pullHom_hom _ _ g q q' hq _ _ a b ha hb a' b' hga hgb :=
    D.hom_pullHom g q q' a b ha hb a' b'
      (by rw [← hga, Category.assoc, ha, hq])
      (by rw [← hgb, Category.assoc, hb, hq]) hga hgb
  hom_self _ q _ a ha := D.hom_self q a ha
  hom_comp _ q _ _ _ a b c ha hb hc := D.hom_comp q a b c ha hb hc

/-- The generated descent datum retains the original chart object. -/
theorem toDescentData_obj (i : ι) : D.toDescentData.obj i = D.obj i := rfl

/-- The all-test comparison is exactly the pullback of the original actual pair map. -/
theorem toDescentData_hom {Y : C} (q : Y ⟶ X) {i j : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    D.toDescentData.hom q a b ha hb =
      pullHom (D.overlap i j).hom (pullback.lift a b (ha.trans hb.symm)) a b
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) := rfl

/-- Restricting the generated datum to the actual double overlap recovers
the original isomorphism, including its native pullback objects. -/
theorem toDescentData_overlapIso (i j : ι) :
    descentOverlapIso D.toDescentData i j = D.overlap i j := by
  apply Iso.ext
  let l := pullback.lift (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j))
    (pullback.condition (f := f i) (g := f j))
  have hl : l = 𝟙 _ := pullback.lift_fst_snd (f i) (f j)
  exact (pairwise_pullHom_congr (D.overlap i j).hom hl
    (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (Category.id_comp _) (Category.id_comp _)).trans (pullHom_id (D.overlap i j).hom)

/-- Chart maps compatible with the original actual pairwise isomorphisms
give a morphism to any full descent datum. Compatibility on other tests is
derived by the existing pullback comparison theorem. -/
def homToDescentData (E : F.DescentData f) (m : ∀ i, D.obj i ⟶ E.obj i)
    (comm : ∀ i j,
      (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m i) ≫
          (descentOverlapIso E i j).hom =
        (D.overlap i j).hom ≫
          (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m j)) :
    D.toDescentData ⟶ E where
  hom := m
  comm _ q _ _ a b ha hb :=
    descentHom_comm_of_pullbacks (F := F) (D₁ := D.toDescentData) (D₂ := E)
      (fun i j => IsPullback.of_hasPullback (f i) (f j)) m
      (fun i j => by
        change (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m i) ≫
            (descentOverlapIso E i j).hom =
          (descentOverlapIso D.toDescentData i j).hom ≫
            (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m j)
        rw [D.toDescentData_overlapIso i j]
        exact comm i j) q a b ha hb

/-- The generated descent morphism retains the original chart map. -/
theorem homToDescentData_hom (E : F.DescentData f) (m : ∀ i, D.obj i ⟶ E.obj i)
    (comm : ∀ i j,
      (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m i) ≫
          (descentOverlapIso E i j).hom =
        (D.overlap i j).hom ≫
          (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m j)) (i : ι) :
    (D.homToDescentData E m comm).hom i = m i := rfl

end PairwiseDescentData

/-- Ordinary pairwise quasi-coherent module data on an actual fppf covering family. -/
abbrev FppfPairwiseModuleDescentData {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :=
  PairwiseDescentData quasiCoherentModulesPseudofunctor cover.f

end SHIGURE.SchemeDescent
