import Mathlib.CategoryTheory.Whiskering

/-! # Comparison squares for changes of presentation

## Implementation notes

The reading functor of Theorem 22.2a(3) chooses a presentation of a
finite projective module. Its assembly is fully faithful, with specified
comparison isomorphisms in both directions. Keep the categories and
the functors abstract here, so all cancellations can be proved by
naturality before the original module and model data are inserted.
-/

universe v w z p

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable.Transport

open CategoryTheory

noncomputable section

/-- Apply one functor to a commutative square before specializing the model categories. -/
private theorem map_commuting_square {C : Type v} {D : Type w} [Category.{z} C] [Category.{p} D]
    (F : C ⥤ D) {A B B' L : C} {a : A ⟶ B} {b : B ⟶ L}
    {c : A ⟶ B'} {d : B' ⟶ L} (e : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, ← F.map_comp, e]

variable {C D E L M N : Type*} [Category C] [Category D] [Category E]
  [Category L] [Category M] [Category N]

/-- Retain the counit in an assembly square, with all functors still abstract. -/
def assemblySquare (a : L ⥤ C) (F : C ⥤ D) {r : D ⥤ M} {b : M ⥤ D}
    (e : r ⋙ b ≅ 𝟭 D) : (a ⋙ F ⋙ r) ⋙ b ≅ a ⋙ F :=
  Functor.isoWhiskerLeft (a ⋙ F) e

/-- The dual square before specifying any presentation. -/
def readingSquare {a : L ⥤ C} {s : C ⥤ L} (e : s ⋙ a ≅ 𝟭 C) (F : C ⥤ D)
    (r : D ⥤ M) : s ⋙ a ⋙ F ⋙ r ≅ F ⋙ r :=
  Functor.isoWhiskerRight e (F ⋙ r)

/-- The intermediate presentation cancels by the specified comparison. -/
def compositionSquare (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    {r : D ⥤ M} {b : M ⥤ D} (e : r ⋙ b ≅ 𝟭 D) (t : E ⥤ N) :
    (a ⋙ F ⋙ r) ⋙ b ⋙ G ⋙ t ≅ a ⋙ (F ⋙ G) ⋙ t :=
  Functor.isoWhiskerRight (assemblySquare a F e) (G ⋙ t)

/-- Naturality of an assembly square with respect to a comparison of changes. -/
theorem assemblySquare_change (a : L ⥤ C) {F G : C ⥤ D} (p : F ≅ G)
    {r : D ⥤ M} {b : M ⥤ D} (e : r ⋙ b ≅ 𝟭 D) (x : L) :
    b.map ((Functor.isoWhiskerLeft a (Functor.isoWhiskerRight p r)).hom.app x) ≫
        (assemblySquare a G e).hom.app x =
      (assemblySquare a F e).hom.app x ≫ p.hom.app (a.obj x) :=
  e.hom.naturality (p.hom.app (a.obj x))

/-- The two-step assembly square uses the original intermediate counit. -/
theorem assemblySquare_comp (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    {r : D ⥤ M} {b : M ⥤ D} (e : r ⋙ b ≅ 𝟭 D)
    {t : E ⥤ N} {c : N ⥤ E} (p : t ⋙ c ≅ 𝟭 E) (x : L) :
    c.map ((compositionSquare a F G e t).hom.app x) ≫
        (assemblySquare a (F ⋙ G) p).hom.app x =
      (assemblySquare b G p).hom.app ((a ⋙ F ⋙ r).obj x) ≫
        G.map ((assemblySquare a F e).hom.app x) :=
  p.hom.naturality (G.map ((assemblySquare a F e).hom.app x))

/-- Insert the identity semantic change before specifying any categories. -/
def insertIdentity {a : L ⥤ C} {s : C ⥤ L} (e : a ⋙ s ≅ 𝟭 L) :
    a ⋙ 𝟭 C ⋙ s ≅ 𝟭 L := e

/-- Full faithfulness computes the inserted unit by taking the preimage
of the specified presentation comparison at the assembled object. -/
theorem assemblySquare_id {a : L ⥤ C} {s : C ⥤ L}
    (h : a.FullyFaithful) (p : s ⋙ a ≅ 𝟭 C) (x : L) :
    a.map (h.preimageIso (p.app (a.obj x))).hom = (assemblySquare a (𝟭 C) p).hom.app x :=
  h.map_preimage _

/-- A comparison on a read object is determined by applying the fully faithful assembly. -/
theorem readingSquare_id {a : L ⥤ C} {s : C ⥤ L} (h : a.FullyFaithful)
    (e : a ⋙ s ≅ 𝟭 L) (p : s ⋙ a ≅ 𝟭 C)
    (unit : ∀ y, a.map ((insertIdentity e).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y) (x : C) :
    (insertIdentity e).hom.app (s.obj x) = (readingSquare p (𝟭 C) s).hom.app x := by
  apply h.map_injective
  rw [unit]
  apply (cancel_mono (p.hom.app x)).mp
  exact (p.hom.naturality (p.hom.app x)).symm

/-- Move a comparison between two changes across the source presentation counit. -/
theorem readingSquare_change {a : L ⥤ C} {s : C ⥤ L} (p : s ⋙ a ≅ 𝟭 C)
    {F G : C ⥤ D} (e : F ≅ G) (r : D ⥤ M) (x : C) :
    (Functor.isoWhiskerLeft a (Functor.isoWhiskerRight e r)).hom.app (s.obj x) ≫
        (readingSquare p G r).hom.app x =
      (readingSquare p F r).hom.app x ≫ r.map (e.hom.app x) :=
  map_commuting_square r (e.hom.naturality (p.hom.app x)).symm

/-- The intermediate presentation comparison commutes with the source counit. -/
theorem readingSquare_comp {a : L ⥤ C} {s : C ⥤ L} (p : s ⋙ a ≅ 𝟭 C)
    (F : C ⥤ D) (G : D ⥤ E) {b : M ⥤ D} {r : D ⥤ M}
    (q : r ⋙ b ≅ 𝟭 D) (t : E ⥤ N) (x : C) :
    (compositionSquare a F G q t).hom.app (s.obj x) ≫
        (readingSquare p (F ⋙ G) t).hom.app x =
      (b ⋙ G ⋙ t).map ((readingSquare p F r).hom.app x) ≫
        (readingSquare q G t).hom.app (F.obj x) :=
  map_commuting_square (G ⋙ t) (q.hom.naturality (F.map (p.hom.app x))).symm

/-- Apply the same two presentations to any specified comparison of semantic changes. -/
def changeSquare (a : L ⥤ C) {F G : C ⥤ D} (e : F ≅ G) (r : D ⥤ M) :
    a ⋙ F ⋙ r ≅ a ⋙ G ⋙ r :=
  Functor.isoWhiskerLeft a (Functor.isoWhiskerRight e r)

/-- The two presentations preserve the identity comparison of semantic changes. -/
theorem changeSquare_refl (a : L ⥤ C) (F : C ⥤ D) (r : D ⥤ M) :
    changeSquare a (Iso.refl F) r = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact r.map_id _

/-- The presentation of a composite comparison is the composite of the presentations. -/
theorem changeSquare_trans (a : L ⥤ C) {F G H : C ⥤ D} (e : F ≅ G) (p : G ≅ H)
    (r : D ⥤ M) :
    changeSquare a (e ≪≫ p) r = changeSquare a e r ≪≫ changeSquare a p r := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact r.map_comp (e.hom.app (a.obj x)) (p.hom.app (a.obj x))

/-- Inserting the identity before the original functor uses the unit of the source presentation. -/
theorem compositionSquare_id_left {a : L ⥤ C} {s : C ⥤ L}
    (e : a ⋙ s ≅ 𝟭 L) (p : s ⋙ a ≅ 𝟭 C)
    (unit : ∀ y, a.map ((insertIdentity e).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y) (F : C ⥤ D) (r : D ⥤ M) :
    compositionSquare a (𝟭 C) F p r =
      Functor.isoWhiskerRight (insertIdentity e) (a ⋙ F ⋙ r) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact congrArg (fun k => (F ⋙ r).map k) (unit x).symm

/-- Inserting the identity after the original functor uses the unit at the read object. -/
theorem compositionSquare_id_right (a : L ⥤ C) (F : C ⥤ D)
    {b : M ⥤ D} {r : D ⥤ M} (h : b.FullyFaithful) (e : b ⋙ r ≅ 𝟭 M)
    (p : r ⋙ b ≅ 𝟭 D)
    (unit : ∀ y, b.map ((insertIdentity e).hom.app y) =
      (assemblySquare b (𝟭 D) p).hom.app y) :
    compositionSquare a F (𝟭 D) p r =
      Functor.isoWhiskerLeft (a ⋙ F ⋙ r) (insertIdentity e) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact (readingSquare_id h e p unit (F.obj (a.obj x))).symm

/-- A comparison of the first change commutes with the intermediate presentation. -/
theorem compositionSquare_change_left (a : L ⥤ C) {F F' : C ⥤ D} (e : F ≅ F') (G : D ⥤ E)
    {r : D ⥤ M} {b : M ⥤ D} (p : r ⋙ b ≅ 𝟭 D) (t : E ⥤ N) :
    Functor.isoWhiskerRight (changeSquare a e r) (b ⋙ G ⋙ t) ≪≫
        compositionSquare a F' G p t =
      compositionSquare a F G p t ≪≫ changeSquare a (Functor.isoWhiskerRight e G) t := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact map_commuting_square (G ⋙ t) (p.hom.naturality (e.hom.app (a.obj x)))

/-- The corresponding compatibility for a comparison of the second change. -/
theorem compositionSquare_change_right (a : L ⥤ C) (F : C ⥤ D) {G G' : D ⥤ E} (e : G ≅ G')
    {r : D ⥤ M} {b : M ⥤ D} (p : r ⋙ b ≅ 𝟭 D) (t : E ⥤ N) :
    Functor.isoWhiskerLeft (a ⋙ F ⋙ r) (changeSquare b e t) ≪≫
        compositionSquare a F G' p t =
      compositionSquare a F G p t ≪≫ changeSquare a (Functor.isoWhiskerLeft F e) t := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact map_commuting_square t (e.hom.naturality (p.hom.app (F.obj (a.obj x)))).symm

/-- The two orders of eliminating intermediate presentations agree for three changes. -/
theorem compositionSquare_assoc {K O : Type*} [Category K] [Category O]
    (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ K)
    {r : D ⥤ M} {b : M ⥤ D} (p : r ⋙ b ≅ 𝟭 D)
    {t : E ⥤ N} {c : N ⥤ E} (q : t ⋙ c ≅ 𝟭 E) (u : K ⥤ O) :
    Functor.isoWhiskerRight (compositionSquare a F G p t) (c ⋙ H ⋙ u) ≪≫
        compositionSquare a (F ⋙ G) H q u =
      Functor.isoWhiskerLeft (a ⋙ F ⋙ r) (compositionSquare b G H q u) ≪≫
        compositionSquare a F (G ⋙ H) p u := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact map_commuting_square (H ⋙ u) (q.hom.naturality (G.map (p.hom.app (F.obj (a.obj x)))))

/-- Paste two commuting squares on either side of a common diagonal. -/
private theorem iso_composites_eq {A B A' B' I J P Q R : C}
    {a : I ≅ A} {b : A ≅ B} {c : B ≅ P} {d : P ≅ J}
    {a' : I ≅ A'} {b' : A' ≅ B'} {c' : B' ≅ Q} {d' : Q ≅ J}
    {x : A ≅ R} {y : R ≅ P} {x' : A' ≅ R} {y' : R ≅ Q}
    (left : b ≪≫ c = x ≪≫ y) (right : b' ≪≫ c' = x' ≪≫ y')
    (top : a ≪≫ x = a' ≪≫ x') (bottom : y ≪≫ d = y' ≪≫ d') :
    (a ≪≫ b) ≪≫ (c ≪≫ d) = (a' ≪≫ b') ≪≫ (c' ≪≫ d') := by
  rw [Iso.trans_assoc a, ← Iso.trans_assoc b, left, Iso.trans_assoc x,
    ← Iso.trans_assoc a, top, bottom, Iso.trans_assoc a', ← Iso.trans_assoc x',
    ← right, Iso.trans_assoc b', ← Iso.trans_assoc a']

/-- Transfer a given commuting diagram of semantic compositors. Naturality at
the middle two functors supplies the lateral squares, and associativity
identifies the comparisons before inserting the given isomorphisms. -/
theorem compositionSquare_paste {K O : Type*} [Category K] [Category O]
    (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ K)
    {r : D ⥤ M} {b : M ⥤ D} (p : r ⋙ b ≅ 𝟭 D)
    {t : E ⥤ N} {c : N ⥤ E} (q : t ⋙ c ≅ 𝟭 E) (u : K ⥤ O)
    {A : C ⥤ E} {B : D ⥤ K} {J : C ⥤ K} (i : F ⋙ G ≅ A) (j : G ⋙ H ≅ B)
    (m : A ⋙ H ≅ J) (n : F ⋙ B ≅ J)
    (compatible : Functor.isoWhiskerRight i H ≪≫ m = Functor.isoWhiskerLeft F j ≪≫ n) :
    Functor.isoWhiskerRight
        (compositionSquare a F G p t ≪≫ changeSquare a i t) (c ⋙ H ⋙ u) ≪≫
      (compositionSquare a A H q u ≪≫ changeSquare a m u) =
    Functor.isoWhiskerLeft (a ⋙ F ⋙ r)
        (compositionSquare b G H q u ≪≫ changeSquare b j u) ≪≫
      (compositionSquare a F B p u ≪≫ changeSquare a n u) := by
  rw [Functor.isoWhiskerRight_trans, Functor.isoWhiskerLeft_trans]
  apply iso_composites_eq (compositionSquare_change_left a i H q u)
    (compositionSquare_change_right a F j p u) (compositionSquare_assoc a F G H p q u)
  rw [← changeSquare_trans, ← changeSquare_trans, compatible]

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable.Transport
