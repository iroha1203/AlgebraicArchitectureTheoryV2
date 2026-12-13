import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplex

/-! # Ordinal naturality for a mixed square evaluated in the nerve -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedMixedSimplex
open CategoryTheory

section Pasting

variable {X C B D E : Type*}
    [Category* X] [Category* C] [Category* B] [Category* D] [Category* E]
    (e : X ⥤ C) (r : C ⥤ B) (a : B ⥤ E) (g : C ⥤ D) (t : D ⥤ E)
    {T : X ⥤ D} (evaluate : T ≅ e ⋙ g) {L R : C ⥤ E}
    (left : r ⋙ a ≅ L) (right : R ≅ g ⋙ t) (square : L ≅ R)

/-- For Theorem 7.7, whisker the given left comparison by evaluation to read the first composite in
the mixed square. -/
private def leftRead : (e ⋙ r) ⋙ a ≅ e ⋙ L :=
  Functor.associator e r a ≪≫ Functor.isoWhiskerLeft e left

/-- For Theorem 7.7, use the evaluation isomorphism and inverse right comparison to read the
transported composite. -/
private def rightRead : T ⋙ t ≅ e ⋙ R :=
  Functor.isoWhiskerRight evaluate t ≪≫ Functor.associator e g t ≪≫
    Functor.isoWhiskerLeft e right.symm

/-- Paste the route identifications around the mixed square of Theorem 7.7 so its target uses the
supplied transport. -/
private def pasting : (e ⋙ r) ⋙ a ≅ T ⋙ t :=
  Functor.associator e r a ≪≫ Functor.isoWhiskerLeft e (left ≪≫ square ≪≫ right) ≪≫
    (Functor.associator e g t).symm ≪≫ Functor.isoWhiskerRight evaluate.symm t

/-- Cancel the inverse comparisons in the pasted square to recover the original Theorem 7.7
isomorphism after evaluation. -/
private theorem pasting_read :
    pasting e r a g t evaluate left right square ≪≫ rightRead e g t evaluate right =
      leftRead e r a left ≪≫ Functor.isoWhiskerLeft e square := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [pasting, rightRead, leftRead, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  rw [t.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

end Pasting

section Ordinal

variable {C D : Type*} [Category* C] [Category* D]
    {X : ℕ → Type*} [∀ n, Category* (X n)]
    (e : ∀ n, X n ≌ ChangeNerveGroupoid C n)

/-- Use the degreewise equivalence of Theorem 7.7 to apply a semantic functor to the reconstructed
chain. -/
private def nativeRoute (F : C ⥤ D) (n : ℕ) := (e n).functor ⋙ changeNerveMap F n

/-- Whisker the evaluation comparison for an ordinal map by the induced nerve functor to reindex the
native route in Theorem 7.7. -/
private def nativeRouteSimplex (F : C ⥤ D) {m n : SimplexCategory} (θ : m ⟶ n) :
    nativeRoute e F n.len ⋙ changeNerveSimplexMap D θ ≅
      evaluatedSimplexMap e θ ⋙ nativeRoute e F m.len :=
  Functor.isoWhiskerRight (evaluatedSimplexMap_evaluation e θ).symm (changeNerveMap F m.len)

/-- For Theorem 7.7, naturality of a given functor isomorphism lets its nerve comparison pass
through native reindexing. -/
private theorem nativeRouteSimplex_naturality {F G : C ⥤ D} (square : F ≅ G)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (e n.len).functor (changeNerveMapIso square n.len))
        (changeNerveSimplexMap D θ) ≪≫ nativeRouteSimplex e G θ =
      nativeRouteSimplex e F θ ≪≫
        Functor.isoWhiskerLeft (evaluatedSimplexMap e θ)
          (Functor.isoWhiskerLeft (e m.len).functor (changeNerveMapIso square m.len)) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  let a := (evaluatedSimplexMap_evaluation e θ).inv.app x
  let comparison := changeNerveMapIso square m.len
  have read := congrArg (fun i => i.hom.app ((e n.len).functor.obj x))
    (changeNerveMapIso_simplex square θ)
  change (changeNerveSimplexMap D θ).map
      ((changeNerveMapIso square n.len).hom.app ((e n.len).functor.obj x)) ≫
      (changeNerveMap G m.len).map a =
    (changeNerveMap F m.len).map a ≫ comparison.hom.app
      ((evaluatedSimplexMap e θ ⋙ (e m.len).functor).obj x)
  change (changeNerveSimplexMap D θ).map
      ((changeNerveMapIso square n.len).hom.app ((e n.len).functor.obj x)) =
    comparison.hom.app (((e n.len).functor ⋙ changeNerveSimplexMap C θ).obj x) at read
  rw [read]
  exact (comparison.hom.naturality a).symm

/-- Use the two degreewise identifications with the native route to transfer Theorem 7.7 reindexing
to the given presentation. -/
private def routeSimplex (F : C ⥤ D) (P : ∀ n, X n ⥤ ChangeNerveGroupoid D n)
    (read : ∀ n, P n ≅ nativeRoute e F n) {m n : SimplexCategory} (θ : m ⟶ n) :
    P n.len ⋙ changeNerveSimplexMap D θ ≅ evaluatedSimplexMap e θ ⋙ P m.len :=
  Functor.isoWhiskerRight (read n.len) (changeNerveSimplexMap D θ) ≪≫
    nativeRouteSimplex e F θ ≪≫ Functor.isoWhiskerLeft (evaluatedSimplexMap e θ) (read m.len).symm

/-- If evaluation recovers the given square in every degree, transfer its ordinal naturality to the
presented routes of Theorem 7.7. -/
private theorem routeSimplex_naturality {F G : C ⥤ D} (square : F ≅ G)
    {P Q : ∀ n, X n ⥤ ChangeNerveGroupoid D n}
    (readP : ∀ n, P n ≅ nativeRoute e F n) (readQ : ∀ n, Q n ≅ nativeRoute e G n)
    (cmp : ∀ n, P n ≅ Q n)
    (reads : ∀ n, cmp n ≪≫ readQ n =
      readP n ≪≫ Functor.isoWhiskerLeft (e n).functor (changeNerveMapIso square n))
    {m n : SimplexCategory} (θ : m ⟶ n) :
    Functor.isoWhiskerRight (cmp n.len) (changeNerveSimplexMap D θ) ≪≫ routeSimplex e G Q readQ θ =
      routeSimplex e F P readP θ ≪≫ Functor.isoWhiskerLeft (evaluatedSimplexMap e θ) (cmp m.len) := by
  let s := evaluatedSimplexMap e θ
  let k := changeNerveSimplexMap D θ
  let endRead := Functor.isoWhiskerLeft s (readQ m.len)
  have start :
      (Functor.isoWhiskerRight (cmp n.len) k ≪≫ routeSimplex e G Q readQ θ) ≪≫ endRead =
        Functor.isoWhiskerRight (cmp n.len ≪≫ readQ n.len) k ≪≫ nativeRouteSimplex e G θ := by
    simp only [routeSimplex, endRead, s, k, Iso.trans_assoc, ← Functor.isoWhiskerLeft_trans,
      Iso.symm_self_id, Functor.isoWhiskerLeft_refl, Iso.trans_refl, Functor.isoWhiskerRight_trans]
  have finish :
      (routeSimplex e F P readP θ ≪≫ Functor.isoWhiskerLeft s (cmp m.len)) ≪≫ endRead =
        Functor.isoWhiskerRight (readP n.len) k ≪≫ nativeRouteSimplex e F θ ≪≫
          Functor.isoWhiskerLeft s
            (Functor.isoWhiskerLeft (e m.len).functor (changeNerveMapIso square m.len)) := by
    simp only [routeSimplex, endRead, s, k, Iso.trans_assoc, ← Functor.isoWhiskerLeft_trans,
      reads m.len, Iso.symm_self_id_assoc]
  have middle :
      Functor.isoWhiskerRight (cmp n.len ≪≫ readQ n.len) k ≪≫ nativeRouteSimplex e G θ =
        Functor.isoWhiskerRight (readP n.len) k ≪≫ nativeRouteSimplex e F θ ≪≫
          Functor.isoWhiskerLeft s
            (Functor.isoWhiskerLeft (e m.len).functor (changeNerveMapIso square m.len)) := by
    rw [reads n.len, Functor.isoWhiskerRight_trans, Iso.trans_assoc,
      nativeRouteSimplex_naturality e square θ]
  have pasted := start.trans (middle.trans finish.symm)
  apply Iso.ext
  apply (cancel_mono endRead.hom).mp
  exact congrArg Iso.hom pasted

end Ordinal

section Mixed

variable {C B D E : Type*} [Category* C] [Category* B] [Category* D] [Category* E]
    {X : ℕ → Type*} [∀ n, Category* (X n)]
    (e : ∀ n, X n ≌ ChangeNerveGroupoid C n)
    (r : C ⥤ B) (a : B ⥤ E) (g : C ⥤ D) (t : D ⥤ E)
    (T : ∀ n, X n ⥤ ChangeNerveGroupoid D n)
    (evaluate : ∀ n, T n ≅ (e n).functor ⋙ changeNerveMap g n)

/-- Keep the two nerve actions separate after evaluation to state the left side of the mixed
compatibility in Theorem 7.7. -/
private def leftRoute (n : ℕ) :=
  ((e n).functor ⋙ changeNerveMap r n) ⋙ changeNerveMap a n

/-- Apply the last nerve action to the supplied degreewise transport for the right side of the mixed
compatibility in Theorem 7.7. -/
private def rightRoute (n : ℕ) := T n ⋙ changeNerveMap t n

/-- The two genuine ordinal routes around the evaluated mixed comparison agree.
The argument is the given comparison on the original path functors in each degree. -/
def Commutes (cmp : ∀ n, leftRoute e r a n ≅ rightRoute t T n)
    {m n : SimplexCategory} (θ : m ⟶ n) : Prop :=
  let left n := leftRead (e n).functor (changeNerveMap r n) (changeNerveMap a n)
    (changeNerveMapComp r a n).symm
  let right n := rightRead (e n).functor (changeNerveMap g n) (changeNerveMap t n)
    (evaluate n) (changeNerveMapComp g t n)
  Functor.isoWhiskerRight (cmp n.len) (changeNerveSimplexMap E θ) ≪≫
      routeSimplex e (g ⋙ t) (rightRoute t T) right θ =
    routeSimplex e (r ⋙ a) (leftRoute e r a) left θ ≪≫
      Functor.isoWhiskerLeft (evaluatedSimplexMap e θ) (cmp m.len)

variable {e r a g t T evaluate} in
/-- Read the ordinal-naturality equality on one original path in the common target. -/
theorem Commutes.app {cmp : ∀ n, leftRoute e r a n ≅ rightRoute t T n}
    {m n : SimplexCategory} {θ : m ⟶ n}
    (h : Commutes e r a g t T evaluate cmp θ) (x : X n.len) :
    let left n := leftRead (e n).functor (changeNerveMap r n) (changeNerveMap a n)
      (changeNerveMapComp r a n).symm
    let right n := rightRead (e n).functor (changeNerveMap g n) (changeNerveMap t n)
      (evaluate n) (changeNerveMapComp g t n)
    (Functor.isoWhiskerRight (cmp n.len) (changeNerveSimplexMap E θ) ≪≫
        routeSimplex e (g ⋙ t) (rightRoute t T) right θ).app x =
      (routeSimplex e (r ⋙ a) (leftRoute e r a) left θ ≪≫
        Functor.isoWhiskerLeft (evaluatedSimplexMap e θ) (cmp m.len)).app x :=
  congrArg (fun comparison => comparison.app x) h

/-- The mixed path comparison constructed from the original transport square is
natural for every ordinal map on the complete path groupoids. -/
theorem commutes_pasting (square : r ⋙ a ≅ g ⋙ t)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    Commutes e r a g t T evaluate (fun n =>
      pasting (e n).functor (changeNerveMap r n) (changeNerveMap a n)
        (changeNerveMap g n) (changeNerveMap t n) (evaluate n)
        (changeNerveMapComp r a n).symm (changeNerveMapComp g t n)
        (changeNerveMapIso square n)) θ :=
  routeSimplex_naturality e square _ _ _ (fun n =>
    pasting_read (e n).functor (changeNerveMap r n) (changeNerveMap a n)
      (changeNerveMap g n) (changeNerveMap t n) (evaluate n)
      (changeNerveMapComp r a n).symm (changeNerveMapComp g t n)
      (changeNerveMapIso square n)) θ

variable {e r a g t T evaluate} in
/-- If two comparisons both commute with reindexing and coincide before
reindexing, their lower-degree comparisons coincide on every reindexed path. -/
theorem Commutes.whiskerLeft_eq {cmp cmp' : ∀ n, leftRoute e r a n ≅ rightRoute t T n}
    {m n : SimplexCategory} {θ : m ⟶ n}
    (first : Commutes e r a g t T evaluate cmp θ) (second : Commutes e r a g t T evaluate cmp' θ)
    (same : cmp n.len = cmp' n.len) :
    Functor.isoWhiskerLeft (evaluatedSimplexMap e θ) (cmp m.len) =
      Functor.isoWhiskerLeft (evaluatedSimplexMap e θ) (cmp' m.len) := by
  let left := routeSimplex e (r ⋙ a) (leftRoute e r a)
    (fun k => leftRead (e k).functor (changeNerveMap r k) (changeNerveMap a k)
      (changeNerveMapComp r a k).symm) θ
  unfold Commutes at first second
  rw [same] at first
  exact Iso.ext ((cancel_epi left.hom).mp (congrArg Iso.hom (first.symm.trans second)))

end Mixed

end SHIGURE.SemanticChanges.EvaluatedMixedSimplex
