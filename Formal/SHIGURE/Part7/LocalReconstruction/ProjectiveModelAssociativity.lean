import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelPullbacks

/-! # Associativity and units of changes of affine model tables

## Implementation notes

A change of semantic categories may vary the coefficient ring, the theory or both.
The comparison used in Theorem 22.2a(3) has the two specified unit
laws. The composition comparisons are natural in each semantic change,
and the two reductions of a triple composite agree. This includes
the nontrivial changes of presentation in the middle. We retain
the functor unitors and associator explicitly to compare the precise
endpoints without expanding the complete composite model functors.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open CategoryTheory PolynomialRealizations Transport

noncomputable section

variable {R S U L : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing L]
  {T V W Z : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
  [IsEmpty W.signature.Rel] [IsEmpty W.signature.Partial]
  [IsEmpty Z.signature.Rel] [IsEmpty Z.signature.Partial]

section FunctorComparisons

variable {C D E L M N : Type*} [Category C] [Category D] [Category E]
  [Category L] [Category M] [Category N]

/-- Keep the original and transferred left unitors in the comparison. -/
theorem unit_first {a : L ⥤ C} {s : C ⥤ L}
    (e : a ⋙ s ≅ 𝟭 L) (p : s ⋙ a ≅ 𝟭 C)
    (unit : ∀ y, a.map ((insertIdentity e).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y) (F : C ⥤ D) (r : D ⥤ M) :
    compositionSquare a (𝟭 C) F p r ≪≫ changeSquare a (Functor.leftUnitor F) r =
      Functor.isoWhiskerRight (insertIdentity e) (a ⋙ F ⋙ r) ≪≫ Functor.leftUnitor _ :=
  congrArg₂ Iso.trans (compositionSquare_id_left e p unit F r) (changeSquare_refl a F r)

/-- Keep the original and transferred right unitors in the comparison. -/
theorem unit_second (a : L ⥤ C) (F : C ⥤ D)
    {b : M ⥤ D} {r : D ⥤ M} (h : b.FullyFaithful) (e : b ⋙ r ≅ 𝟭 M)
    (p : r ⋙ b ≅ 𝟭 D)
    (unit : ∀ y, b.map ((insertIdentity e).hom.app y) =
      (assemblySquare b (𝟭 D) p).hom.app y) :
    compositionSquare a F (𝟭 D) p r ≪≫ changeSquare a (Functor.rightUnitor F) r =
      Functor.isoWhiskerLeft (a ⋙ F ⋙ r) (insertIdentity e) ≪≫ Functor.rightUnitor _ :=
  congrArg₂ Iso.trans (compositionSquare_id_right a F h e p unit) (changeSquare_refl a F r)

/-- At abstract categories, use the identity component of each associator once. -/
private theorem square_assoc {K O : Type*} [Category K] [Category O]
    (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ K)
    {r : D ⥤ M} {b : M ⥤ D} (p : r ⋙ b ≅ 𝟭 D)
    {t : E ⥤ N} {c : N ⥤ E} (q : t ⋙ c ≅ 𝟭 E) (u : K ⥤ O) :
    Functor.isoWhiskerRight (compositionSquare a F G p t) (c ⋙ H ⋙ u) ≪≫
        compositionSquare a (F ⋙ G) H q u ≪≫ changeSquare a (Functor.associator F G H) u =
      Functor.associator (a ⋙ F ⋙ r) (b ⋙ G ⋙ t) (c ⋙ H ⋙ u) ≪≫
        Functor.isoWhiskerLeft (a ⋙ F ⋙ r) (compositionSquare b G H q u) ≪≫
          compositionSquare a F (G ⋙ H) p u := by
  have h : changeSquare a (Functor.associator F G H) u = Iso.refl _ :=
    changeSquare_refl a _ u
  rw [h, Iso.trans_refl, compositionSquare_assoc]
  exact (Iso.refl_trans _).symm

/-- The same reassociation around an arbitrary square of semantic compositors. -/
theorem square_paste {K O : Type*} [Category K] [Category O]
    (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ K)
    {r : D ⥤ M} {b : M ⥤ D} (p : r ⋙ b ≅ 𝟭 D)
    {t : E ⥤ N} {c : N ⥤ E} (q : t ⋙ c ≅ 𝟭 E) (u : K ⥤ O)
    {A : C ⥤ E} {B : D ⥤ K} {J : C ⥤ K} (i : F ⋙ G ≅ A) (j : G ⋙ H ≅ B)
    (m : A ⋙ H ≅ J) (n : F ⋙ B ≅ J)
    (compatible : Functor.isoWhiskerRight i H ≪≫ m =
      Functor.associator F G H ≪≫ Functor.isoWhiskerLeft F j ≪≫ n) :
    Functor.isoWhiskerRight
        (compositionSquare a F G p t ≪≫ changeSquare a i t) (c ⋙ H ⋙ u) ≪≫
      (compositionSquare a A H q u ≪≫ changeSquare a m u) =
    Functor.associator (a ⋙ F ⋙ r) (b ⋙ G ⋙ t) (c ⋙ H ⋙ u) ≪≫
      Functor.isoWhiskerLeft (a ⋙ F ⋙ r)
          (compositionSquare b G H q u ≪≫ changeSquare b j u) ≪≫
        (compositionSquare a F B p u ≪≫ changeSquare a n u) := by
  have assoc_refl : Functor.associator F G H = Iso.refl _ := rfl
  rw [assoc_refl, Iso.refl_trans] at compatible
  exact (compositionSquare_paste a F G H p q u i j m n compatible).trans
    (Iso.refl_trans _).symm

end FunctorComparisons

/-- Transfer preserves the identity comparison on any change. -/
theorem transferIso_refl (F : SchemeModels R T ⥤ SchemeModels S V) :
    transferIso (Iso.refl F) = Iso.refl (transfer F) :=
  changeSquare_refl (assembly R T) F (reading S V)

/-- The comparison of two presentations of equal changes is the equality comparison. -/
theorem transferIso_eqToIso {F G : SchemeModels R T ⥤ SchemeModels S V} (e : F = G) :
    transferIso (eqToIso e) = eqToIso (congrArg transfer e) := by
  subst G
  exact transferIso_refl F

/-- Transfer respects arbitrary successive natural comparisons between semantic changes. -/
theorem transferIso_trans {F G H : SchemeModels R T ⥤ SchemeModels S V} (e : F ≅ G) (p : G ≅ H) :
    transferIso (e ≪≫ p) = transferIso e ≪≫ transferIso p :=
  changeSquare_trans (assembly R T) e p (reading S V)

/-- The left unit uses the original presentation comparison of the source. -/
theorem transferComp_id_left (F : SchemeModels R T ⥤ SchemeModels S V) :
    transferComp (𝟭 (SchemeModels R T)) F ≪≫ transferIso (Functor.leftUnitor F) =
      Functor.isoWhiskerRight (transferId R T) (transfer F) ≪≫ Functor.leftUnitor _ :=
  unit_first (assemblyReading R T) (readingAssembly R T) transferId_map
    F (reading S V)

/-- The right unit uses the original presentation comparison of the destination. -/
theorem transferComp_id_right (F : SchemeModels R T ⥤ SchemeModels S V) :
    transferComp F (𝟭 (SchemeModels S V)) ≪≫ transferIso (Functor.rightUnitor F) =
      Functor.isoWhiskerLeft (transfer F) (transferId S V) ≪≫ Functor.rightUnitor _ :=
  unit_second (assembly R T) F (fullyFaithful S V) (assemblyReading S V)
    (readingAssembly S V) transferId_map

/-- The comparison of two successive changes is natural in the first change. -/
theorem transferComp_change_left {F F' : SchemeModels R T ⥤ SchemeModels S V} (e : F ≅ F')
    (G : SchemeModels S V ⥤ SchemeModels U W) :
    Functor.isoWhiskerRight (transferIso e) (transfer G) ≪≫ transferComp F' G =
      transferComp F G ≪≫ transferIso (Functor.isoWhiskerRight e G) :=
  compositionSquare_change_left (assembly R T) e G (readingAssembly S V) (reading U W)

/-- The same compatibility holds for any comparison of the second change. -/
theorem transferComp_change_right (F : SchemeModels R T ⥤ SchemeModels S V)
    {G G' : SchemeModels S V ⥤ SchemeModels U W} (e : G ≅ G') :
    Functor.isoWhiskerLeft (transfer F) (transferIso e) ≪≫ transferComp F G' =
      transferComp F G ≪≫ transferIso (Functor.isoWhiskerLeft F e) :=
  compositionSquare_change_right (assembly R T) F e (readingAssembly S V) (reading U W)

/-- Three successive affine changes have a single comparison, independent
of the order in which the two intermediate presentations are eliminated. -/
theorem transferComp_assoc (F : SchemeModels R T ⥤ SchemeModels S V) (G : SchemeModels S V ⥤ SchemeModels U W)
    (H : SchemeModels U W ⥤ SchemeModels L Z) :
    Functor.isoWhiskerRight (transferComp F G) (transfer H) ≪≫ transferComp (F ⋙ G) H ≪≫
        transferIso (Functor.associator F G H) =
      Functor.associator (transfer F) (transfer G) (transfer H) ≪≫
        Functor.isoWhiskerLeft (transfer F) (transferComp G H) ≪≫ transferComp F (G ⋙ H) :=
  square_assoc (assembly R T) F G H (readingAssembly S V) (readingAssembly U W)
    (reading L Z)

/-- A chosen unit before a change gives the same two routes over the source presentation. -/
theorem transferCompIso_id_left {I : SchemeModels R T ⥤ SchemeModels R T} (e : I ≅ 𝟭 _)
    (F : SchemeModels R T ⥤ SchemeModels S V) :
    transferComp I F ≪≫ transferIso (Functor.isoWhiskerRight e F ≪≫ Functor.leftUnitor F) =
      Functor.isoWhiskerRight (transferIso e ≪≫ transferId R T) (transfer F) ≪≫
        Functor.leftUnitor _ := by
  rw [transferIso_trans, ← Iso.trans_assoc, ← transferComp_change_left,
    Iso.trans_assoc, transferComp_id_left, ← Iso.trans_assoc, ← Functor.isoWhiskerRight_trans]

/-- A chosen unit after the change is preserved over the destination presentation. -/
theorem transferCompIso_id_right (F : SchemeModels R T ⥤ SchemeModels S V)
    {I : SchemeModels S V ⥤ SchemeModels S V} (e : I ≅ 𝟭 _) :
    transferComp F I ≪≫ transferIso (Functor.isoWhiskerLeft F e ≪≫ Functor.rightUnitor F) =
      Functor.isoWhiskerLeft (transfer F) (transferIso e ≪≫ transferId S V) ≪≫
        Functor.rightUnitor _ := by
  rw [transferIso_trans, ← Iso.trans_assoc, ← transferComp_change_right,
    Iso.trans_assoc, transferComp_id_right, ← Iso.trans_assoc, ← Functor.isoWhiskerLeft_trans]

/-- The same conclusion for any coherent triple of coefficient or
interpretation changes, including their specified comparison isomorphisms. -/
theorem transferCompIso_assoc (F : SchemeModels R T ⥤ SchemeModels S V) (G : SchemeModels S V ⥤ SchemeModels U W)
    (H : SchemeModels U W ⥤ SchemeModels L Z) {A : SchemeModels R T ⥤ SchemeModels U W}
    {B : SchemeModels S V ⥤ SchemeModels L Z} {J : SchemeModels R T ⥤ SchemeModels L Z}
    (i : F ⋙ G ≅ A) (j : G ⋙ H ≅ B) (m : A ⋙ H ≅ J) (n : F ⋙ B ≅ J)
    (compatible : Functor.isoWhiskerRight i H ≪≫ m =
      Functor.associator F G H ≪≫ Functor.isoWhiskerLeft F j ≪≫ n) :
    Functor.isoWhiskerRight (transferComp F G ≪≫ transferIso i) (transfer H) ≪≫
        (transferComp A H ≪≫ transferIso m) =
      Functor.associator (transfer F) (transfer G) (transfer H) ≪≫
        Functor.isoWhiskerLeft (transfer F) (transferComp G H ≪≫ transferIso j) ≪≫
          (transferComp F B ≪≫ transferIso n) :=
  square_paste (assembly R T) F G H (readingAssembly S V) (readingAssembly U W)
    (reading L Z) i j m n compatible

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
