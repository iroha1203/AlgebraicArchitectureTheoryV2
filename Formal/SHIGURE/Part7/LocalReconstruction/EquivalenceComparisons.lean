import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.HomCongr

/-! # Reading and assembly along equivalences of different sizes (§22.2)

## Implementation notes

A sheaf and its tables can use different universes and return different
names for the same carrier. Keep the unit and counit at each change of
presentation. The transport on comparisons is the fully faithful map of
the functor category, followed by the two specified identifications of
endpoints. The same identifications occur in the squares for reading
and assembly. Replacing them by equalities of functors would require
strict inverses and would exclude the presentation by all test algebras.
-/

noncomputable section
universe u v w x y z i j k l m n

namespace SHIGURE.Reconstruction.EquivalenceTransport

open CategoryTheory CategoryTheory.Functor

variable {C : Type u} [Category.{i} C] {D : Type v} [Category.{j} D]
    {E : Type w} [Category.{k} E] {L : Type x} [Category.{l} L]
    {M : Type y} [Category.{m} M] {N : Type z} [Category.{n} N]
    (e : C ≌ L) (d : D ≌ M) (b : E ≌ N)

/-- Assemble at the source, use the original operation on every map, and read at the target. -/
def transport (F : C ⥤ D) : L ⥤ M :=
  e.inverse ⋙ F ⋙ d.functor

/-- The square for reading a restriction or coefficient change. -/
def reading (F : C ⥤ D) : e.functor ⋙ transport e d F ≅ F ⋙ d.functor :=
  isoWhiskerRight e.unitIso.symm (F ⋙ d.functor)

/-- Assembly of the local result recovers the operation on the assembled input. -/
def assembly (F : C ⥤ D) : transport e d F ⋙ d.inverse ≅ e.inverse ⋙ F :=
  isoWhiskerLeft (e.inverse ⋙ F) d.unitIso.symm

/-- Insert the inverse of the source counit to compare the two identities. -/
def identity : 𝟭 L ≅ transport e e (𝟭 C) :=
  e.counitIso.symm

/-- Remove the intermediate reading and assembly in a two-stage change. -/
def composition (F : C ⥤ D) (G : D ⥤ E) :
    transport e d F ⋙ transport d b G ≅ transport e b (F ⋙ G) :=
  isoWhiskerLeft (e.inverse ⋙ F) (isoWhiskerRight d.unitIso.symm (G ⋙ b.functor))

section Endpoints

variable {F G : C ⥤ D} {U V : L ⥤ M} (h : U ≅ transport e d F) (k : V ≅ transport e d G)

/-- Reading at an independently specified local endpoint. -/
def readingAt : e.functor ⋙ U ≅ F ⋙ d.functor :=
  isoWhiskerLeft e.functor h ≪≫ reading e d F

/-- Assembly at the same local endpoint. -/
def assemblyAt : U ⋙ d.inverse ≅ e.inverse ⋙ F :=
  isoWhiskerRight h d.inverse ≪≫ assembly e d F

/-- At the transported functor itself there is no extra change of names on reading. -/
theorem readingAt_refl :
    readingAt e d (Iso.refl (transport e d F)) = reading e d F := by
  rw [readingAt, isoWhiskerLeft_refl, Iso.refl_trans]

/-- At the transported functor itself there is no extra change of names on assembly. -/
theorem assemblyAt_refl :
    assemblyAt e d (Iso.refl (transport e d F)) = assembly e d F := by
  rw [assemblyAt, isoWhiskerRight_refl, Iso.refl_trans]

/-- The bijection on natural comparisons, allowing different local endpoint functors. -/
def comparison : (F ≅ G) ≃ (U ≅ V) :=
  let P : (C ⥤ D) ≌ (L ⥤ M) := e.congrLeft.trans d.congrRight
  P.fullyFaithfulFunctor.isoEquiv.trans (Iso.isoCongr h.symm k.symm)

/-- The original comparison evaluated on every assembled input, with both
endpoint identifications retained. -/
theorem comparison_apply (α : F ≅ G) :
    comparison e d h k α =
      h ≪≫ isoWhiskerLeft e.inverse (isoWhiskerRight α d.functor) ≪≫ k.symm := rfl

/-- Moving the target identification to the other side gives a square of local functors. -/
theorem comparison_square (α : F ≅ G) :
    comparison e d h k α ≪≫ k =
      h ≪≫ isoWhiskerLeft e.inverse (isoWhiskerRight α d.functor) := by
  rw [comparison_apply, Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- Whiskering on the reading side retains the whole comparison, at both endpoints. -/
theorem reading_comparison (α : F ≅ G) :
    isoWhiskerLeft e.functor (comparison e d h k α) ≪≫ readingAt e d k =
      readingAt e d h ≪≫ isoWhiskerRight α d.functor := by
  have q :
      isoWhiskerLeft e.functor (isoWhiskerLeft e.inverse (isoWhiskerRight α d.functor)) ≪≫
        reading e d G = reading e d F ≪≫ isoWhiskerRight α d.functor :=
    isoWhiskerLeft_trans_isoWhiskerRight e.unitIso.symm (isoWhiskerRight α d.functor)
  rw [readingAt, readingAt, ← Iso.trans_assoc, ← isoWhiskerLeft_trans, comparison_square,
    isoWhiskerLeft_trans, Iso.trans_assoc, q, Iso.trans_assoc]

/-- In the assembly square the unit is natural for every component of the
original comparison. The whole isomorphism is recovered, including its inverse. -/
theorem assembly_comparison (α : F ≅ G) :
    isoWhiskerRight (comparison e d h k α) d.inverse ≪≫ assemblyAt e d k =
      assemblyAt e d h ≪≫ isoWhiskerLeft e.inverse α := by
  have q :
      isoWhiskerRight (isoWhiskerLeft e.inverse (isoWhiskerRight α d.functor)) d.inverse ≪≫
        assembly e d G = assembly e d F ≪≫ isoWhiskerLeft e.inverse α := by
    apply Iso.ext
    ext a
    exact d.unitInv_naturality (α.hom.app (e.inverse.obj a))
  rw [assemblyAt, assemblyAt, ← Iso.trans_assoc, ← isoWhiskerRight_trans, comparison_square,
    isoWhiskerRight_trans, Iso.trans_assoc, q, Iso.trans_assoc]

/-- The assembly equation alone determines a comparison. -/
theorem comparison_iff (α : F ≅ G) (δ : U ≅ V) :
    comparison e d h k α = δ ↔
      isoWhiskerRight δ d.inverse ≪≫ assemblyAt e d k =
        assemblyAt e d h ≪≫ isoWhiskerLeft e.inverse α := by
  refine ⟨fun q => q ▸ assembly_comparison e d h k α, fun q => ?_⟩
  have m := congrArg Iso.hom ((assembly_comparison e d h k α).trans q.symm)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.cancel_iso_hom_right] at m
  apply Iso.ext
  ext a
  exact d.inverse.map_injective (NatTrans.congr_app m a)

/-- The two squares use exactly the same local comparison. -/
theorem comparison_squares (α : F ≅ G) (δ : U ≅ V) :
    δ = comparison e d h k α ↔
      isoWhiskerLeft e.functor δ ≪≫ readingAt e d k =
        readingAt e d h ≪≫ isoWhiskerRight α d.functor ∧
      isoWhiskerRight δ d.inverse ≪≫ assemblyAt e d k =
        assemblyAt e d h ≪≫ isoWhiskerLeft e.inverse α :=
  ⟨fun q => q.symm ▸ ⟨reading_comparison e d h k α, assembly_comparison e d h k α⟩,
    fun q => ((comparison_iff e d h k α δ).mpr q.2).symm⟩

/-- Each original comparison has exactly one local reading compatible with both squares. -/
theorem unique_local (α : F ≅ G) :
    ∃! δ : U ≅ V,
      isoWhiskerLeft e.functor δ ≪≫ readingAt e d k =
        readingAt e d h ≪≫ isoWhiskerRight α d.functor ∧
      isoWhiskerRight δ d.inverse ≪≫ assemblyAt e d k =
        assemblyAt e d h ≪≫ isoWhiskerLeft e.inverse α :=
  ⟨comparison e d h k α, ⟨reading_comparison e d h k α, assembly_comparison e d h k α⟩,
    fun δ q => ((comparison_iff e d h k α δ).mpr q.2).symm⟩

/-- Conversely every compatible or independently supplied local comparison
recovers exactly one original comparison, with no surjectivity hypothesis. -/
theorem unique_original (δ : U ≅ V) :
    ∃! α : F ≅ G,
      isoWhiskerLeft e.functor δ ≪≫ readingAt e d k =
        readingAt e d h ≪≫ isoWhiskerRight α d.functor ∧
      isoWhiskerRight δ d.inverse ≪≫ assemblyAt e d k =
        assemblyAt e d h ≪≫ isoWhiskerLeft e.inverse α := by
  obtain ⟨α, rfl⟩ := (comparison e d h k).surjective δ
  exact ⟨α, ⟨reading_comparison e d h k α, assembly_comparison e d h k α⟩,
    fun β q => (comparison e d h k).injective ((comparison_iff e d h k β _).mpr q.2)⟩

end Endpoints

/-- The counit and the unit cancel at the identity on the reading side. -/
theorem reading_identity : readingAt e e (identity e) = Iso.refl e.functor := by
  apply Iso.ext
  ext a
  exact e.counitInv_functor_comp a

/-- The opposite triangle gives the identity on the assembly side. -/
theorem assembly_identity : assemblyAt e e (identity e) = Iso.refl e.inverse := by
  apply Iso.ext
  ext a
  exact e.inverse_counitInv_comp a

/-- The reading square for a composite is the pasting of the two individual squares. -/
theorem reading_composition (F : C ⥤ D) (G : D ⥤ E) :
    readingAt e b (composition e d b F G) =
      isoWhiskerRight (reading e d F) (transport d b G) ≪≫ isoWhiskerLeft F (reading d b G) := by
  apply Iso.ext
  ext a
  let f := F.map (e.unitInv.app a)
  let K := G ⋙ b.functor
  change K.map (d.unitInv.app _) ≫ K.map f =
    K.map (d.inverse.map (d.functor.map f)) ≫ K.map (d.unitInv.app _)
  rw [← K.map_comp, ← K.map_comp, d.unitInv_naturality]

/-- Assembly at a two-stage change agrees with assembling once at each stage. -/
theorem assembly_composition (F : C ⥤ D) (G : D ⥤ E) :
    assemblyAt e b (composition e d b F G) =
      isoWhiskerLeft (transport e d F) (assembly d b G) ≪≫ isoWhiskerRight (assembly e d F) G := by
  apply Iso.ext
  ext a
  exact b.unitInv_naturality (G.map (d.unitInv.app (F.obj (e.inverse.obj a))))

end SHIGURE.Reconstruction.EquivalenceTransport
