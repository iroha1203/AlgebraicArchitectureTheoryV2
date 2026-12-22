import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedParts
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.SingleObj

/-! # Two fixed identifications of a single record in Setting 22.4

## Implementation notes

Use the one-object groupoid of the cyclic group of order two for both
records and fixed diagrams. Restriction and all primitive readings are
identities. The fixed diagram selects the sole object. Its two possible
identifications give distinct, isomorphic objects of the pullback.

The terminal input, constant endpoint and unrestricted evaluation isolate
the identification. Transport along the identity enters the final functor
of (22.4) through the unit of the input reading. Choosing record preimages
by essential surjectivity identifies the two fixed graphs in this transport.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.FixedNamesExamples

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

/-- The automorphism group of the fixed diagram in this instance of Setting 22.4. -/
abbrev Two := Multiplicative (Fin 2)

/-- The unique object common to records and fixed diagrams. -/
abbrev star := SingleObj.star Two

/-- The nonidentity fixed identification is its own inverse. -/
def flip : star ≅ star :=
  ⟨Multiplicative.ofAdd (1 : Fin 2), Multiplicative.ofAdd (1 : Fin 2), rfl, rfl⟩

/-- The two choices of fixed graph differ already on their forward arrows. -/
theorem fixed_ne : (Iso.refl star).hom ≠ flip.hom :=
  (by decide : (0 : Fin 2) ≠ 1)

/-- The sole input at the fixed coefficient of Construction 20.5. -/
abbrev point : Discrete Unit := ⟨()⟩

/-- The record groupoid has strict identity transport and constant endpoint. -/
def records : Records (Discrete Unit) :=
  fixed ((Functor.const (SingleObj Two)).obj point) ((Functor.const _).obj point)

/-- Restriction to the fixed part acts by the identity on both automorphisms. -/
def restriction : FamilyComparison records.changes records.changes :=
  fixedEndpoint (𝟭 (SingleObj Two)) (Discrete Unit)

/-- The constant input at the unique object selects the fixed diagram. -/
def diagram : FamilyComparison (terminalGroupoidFamily (B := Discrete Unit)) records.changes :=
  (fixed (𝟭 (SingleObj Two)) ((Functor.const (Discrete Unit)).obj star)).point

/-- The primitive record and endpoint rows before specifying any fixed identification. -/
def rows : Presentation records :=
  Row.presentation (R := records)
    (fun _ => Row.ofEquivalence (CategoryTheory.Equivalence.refl (C := SingleObj Two)))
    (fun _ => Row.ofEquivalence (CategoryTheory.Equivalence.refl (C := Discrete Unit)))

/-- Read the fixed diagram by its identity equivalence in Setting 22.4. -/
def fixedRow : Row (records.changes.obj ⟨point⟩) :=
  Row.ofEquivalence (CategoryTheory.Equivalence.refl (C := SingleObj Two))

/-- Setting 22.4 adds the chosen identification using the actual fixed-part pullback. -/
def presentation : Presentation (records.withFixed restriction diagram) :=
  rows.withFixed restriction diagram (fun _ => fixedRow)

/-- One underlying record with the specified fixed identification of Construction 20.5. -/
def record (i : star ≅ star) : (records.withFixed restriction diagram).changes.obj ⟨point⟩ :=
  endpointFiberObj (𝟭 _) star star i

/-- The raw fixed record remembers the selected graph, even for isomorphic choices. -/
theorem record_ne : record (Iso.refl star) ≠ record flip :=
  fun h => fixed_ne (congrArg (fun x : (records.withFixed restriction diagram).changes.obj
    ⟨point⟩ => (x.iso.hom : Two)) h)

/-- The first comparison is the nonidentity automorphism and the second is terminal. -/
def comparison : record (Iso.refl star) ≅ record flip :=
  CategoricalPullback.mkIso flip.symm (Iso.refl _) (by
    change flip.inv ≫ flip.hom = 𝟙 star ≫ 𝟙 star
    rw [Iso.inv_hom_id, Category.id_comp])

/-- Identity primitive readings preserve each fixed graph literally. -/
theorem read_record (i : star ≅ star) :
    (presentation.record point).functor.obj (record i) = record i := by
  apply congrArg record
  apply Iso.ext
  change 𝟙 star ≫ i.hom ≫ 𝟙 star = i.hom
  rw [Category.id_comp, Category.comp_id]

/-- Row assembly recovers each chosen identification via the prescribed inverse. -/
theorem assemble_record (i : star ≅ star) :
    (presentation.record point).inverse.obj (record i) = record i := by
  have h := Row.pullback_inverse (Row.ofEquivalence (rows.record point))
    (Row.ofEquivalence (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1})))
    fixedRow (restriction.app point) (diagram.app point) (record i)
  exact congrArg record h.2.2

/-- A single allowed value satisfies comparison invariance and (20.2a) for both choices. -/
def evaluation : Evaluation (records.withFixed restriction diagram) where
  values := (Functor.const _).obj Unit
  allowed := ⊤
  read _ _ _ := ()
  invariant _ {_ _} _ _ _ _ := rfl
  natural _ _ _ := rfl

/-- The corresponding solution of (20.2) with terminal input, endpoint and value. -/
def solution (i : star ≅ star) : evaluation.Total :=
  ⟨point, evaluation.atInputObj point (record i) (Iso.refl _) ⟨(), trivial⟩ rfl⟩

/-- Construction 20.5 transports each additional fixed graph along the identity. -/
theorem push_record (i : star ≅ star) :
    (push (solution i) (𝟙 point)).fiber.fst.fst = record i := by
  have h := Records.push_fixed records restriction diagram evaluation (solution i) (𝟙 point)
  refine congrArg record (h.trans ?_)
  apply Iso.ext
  change 𝟙 star ≫ i.hom ≫ 𝟙 star = i.hom
  rw [Category.id_comp, Category.comp_id]

/-- The local action assembles, pushes and reads back the same fixed graph. -/
theorem transport_record (i : star ≅ star) :
    (presentation.localRecords.changes.map (𝟙 point).toLoc).toFunctor.obj (record i) =
      record i := by
  rw [presentation.record_map, Functor.comp_obj, assemble_record, Functor.comp_obj]
  exact (congrArg (presentation.record point).functor.obj (push_record i)).trans (read_record i)

/-- In (22.4), both the local push and the final reading retain the specified
identification of the record, with its inverse and the common allowed value. -/
theorem solution_record (i : star ≅ star) :
    let x := (presentation.total evaluation).obj (solution i)
    let y := (presentation.reading evaluation CategoryTheory.Equivalence.refl).obj (solution i)
    (push x (𝟙 point)).fiber.fst.fst = record i ∧
      y.fiber.fst.fst = record i ∧ y.fiber.snd.as.val = () := by
  let T := (presentation.localRecords.changes.map (𝟙 point).toLoc).toFunctor
  have h := (congrArg T.obj (read_record i)).trans (transport_record i)
  exact ⟨h, h, rfl⟩

/-- The map of the underlying records extends to a comparison of solutions
over the same input by (22.6). Both endpoint and value conditions are terminal. -/
def solutionComparison : solution (Iso.refl star) ≅ solution flip := by
  letI := evaluation.total_isGroupoid
  exact asIso (evaluation.compare _ _ (𝟙 point)
    (eqToHom (push_record (Iso.refl star)) ≫ comparison.hom)
    (by apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim) rfl)

/-- The actual local transport and final reading of (22.4) separate the two
fixed graphs, while the isomorphism between the solutions is still available. -/
theorem distinct_readings :
    let T := (presentation.localRecords.changes.map (𝟙 point).toLoc).toFunctor
    let F := presentation.reading evaluation CategoryTheory.Equivalence.refl
    T.obj (record (Iso.refl star)) ≠ T.obj (record flip) ∧
      (F.obj (solution (Iso.refl star))).fiber.fst.fst ≠ (F.obj (solution flip)).fiber.fst.fst ∧
      Nonempty (F.obj (solution (Iso.refl star)) ≅ F.obj (solution flip)) := by
  intro T F
  exact ⟨fun h => record_ne ((transport_record _).symm.trans (h.trans (transport_record _))),
    fun h => record_ne ((solution_record _).2.1.symm.trans (h.trans (solution_record _).2.1)),
    ⟨F.mapIso solutionComparison⟩⟩

/-- Isomorphic targets have equal predicates of possible preimages. The
inverse selected by essential surjectivity therefore chooses the same object. -/
private theorem same_preimage {X Y : Type} [Category.{0} X] [Category.{0} Y]
    (F : X ⥤ Y) [F.IsEquivalence] {x y : Y} (i : x ≅ y) :
    F.asEquivalence.inverse.obj x = F.asEquivalence.inverse.obj y := by
  let preimages : Y → {p : X → Prop // ∃ z, p z} := fun t =>
    ⟨fun z => Nonempty (F.obj z ≅ t), Functor.EssSurj.mem_essImage (F := F) t⟩
  have h : preimages x = preimages y := by
    apply Subtype.ext
    exact funext fun _ => propext ⟨Nonempty.map (· ≪≫ i), Nonempty.map (· ≪≫ i.symm)⟩
  exact congrArg (fun p => p.property.choose) h

/-- Keep the primitive data and forward functor, changing the fixed-part
inverse to the representative selected by essential surjectivity. -/
private def byRepresentatives : Presentation (records.withFixed restriction diagram) :=
  { presentation with record := fun a => (presentation.record a).functor.asEquivalence }

/-- The specified inverse separates the two fixed graphs that the inverse
chosen by essential surjectivity identifies. -/
theorem inverse_names :
    let E := presentation.record point
    let D := byRepresentatives.record point
    E.inverse.obj (record (Iso.refl star)) ≠ E.inverse.obj (record flip) ∧
      D.inverse.obj (record (Iso.refl star)) = D.inverse.obj (record flip) := by
  intro E D
  exact ⟨fun h => record_ne ((assemble_record _).symm.trans (h.trans (assemble_record _))),
    same_preimage E.functor comparison⟩

/-- Choosing representatives loses the extra fixed graph both on the local
identity action and on the output record of the final functor of (22.4). -/
theorem representatives_identify :
    let T := (byRepresentatives.localRecords.changes.map (𝟙 point).toLoc).toFunctor
    let F := byRepresentatives.reading evaluation CategoryTheory.Equivalence.refl
    T.obj (record (Iso.refl star)) = T.obj (record flip) ∧
      (F.obj (solution (Iso.refl star))).fiber.fst.fst = (F.obj (solution flip)).fiber.fst.fst := by
  intro T F
  let S := ((records.withFixed restriction diagram).changes.map (𝟙 point).toLoc).toFunctor
  have h := congrArg (presentation.record point).functor.obj (congrArg S.obj inverse_names.2)
  exact ⟨h, (congrArg T.obj (read_record _)).trans
    (h.trans (congrArg T.obj (read_record _)).symm)⟩

/-- In this terminal model all other coordinates of a solution are unique
once its fixed record is given, even for the representative-based reading. -/
private theorem solution_ext
    {x y : byRepresentatives.Local evaluation CategoryTheory.Equivalence.refl}
    (h : x.fiber.fst.fst = y.fiber.fst.fst) : x = y := by
  rcases x with ⟨⟨⟨⟩⟩, ⟨⟨c, ⟨⟨⟩⟩, a⟩, ⟨⟨⟨⟩, _⟩⟩, e⟩⟩
  rcases y with ⟨⟨⟨⟩⟩, ⟨⟨d, ⟨⟨⟩⟩, b⟩, ⟨⟨⟨⟩, _⟩⟩, f⟩⟩
  change c = d at h
  subst d
  have ab : a = b := Iso.ext (Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _)
  subst b
  have ef : e = f := Iso.ext (Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _)
  subst f
  rfl

/-- For the same two solutions of Construction 20.5, the specified inverse
separates the entire output objects of (22.4) and the other inverse identifies them. -/
theorem solution_names :
    let F := presentation.reading evaluation CategoryTheory.Equivalence.refl
    let G := byRepresentatives.reading evaluation CategoryTheory.Equivalence.refl
    let x := solution (Iso.refl star)
    let y := solution flip
    F.obj x ≠ F.obj y ∧ G.obj x = G.obj y := by
  let project : presentation.Local evaluation CategoryTheory.Equivalence.refl →
      presentation.records point := fun z => z.fiber.fst.fst
  exact ⟨fun h => distinct_readings.2.1 (congrArg project h),
    solution_ext representatives_identify.2⟩

end SHIGURE.Reconstruction.Relative.FixedNamesExamples
