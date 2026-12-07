import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePaths

/-! # Path evaluation along an equivalence of change presentations

An equivalence of one-edge changes induces an equivalence on paths of
every length with the specified endpoint identifications. The concrete
path functor retains the original vertex comparisons and maps each
original edge comparison by the one-edge equivalence.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C] {E : Type w} [Groupoid.{z} E]
variable (F : E ⥤ ChangeGroupoid C)

/-- Evaluate original edge objects and comparisons in the same witnessed path. -/
def changePathsReindex (n : ℕ) : GeneralChangePath F n ⥤ ChangeNervePaths C n where
  obj x :=
    { vertex := x.vertex
      edge := fun i => F.obj (x.edge i)
      sourceIso := x.sourceIso
      targetIso := x.targetIso }
  map a :=
    { vertex := a.vertex
      edge := fun i => F.map (a.edge i)
      source_comm := a.source_comm
      target_comm := a.target_comm }
  map_id x := by
    apply GeneralChangePathHom.ext
    · rfl
    · funext i; exact F.map_id (x.edge i)
  map_comp a b := by
    apply GeneralChangePathHom.ext
    · rfl
    · funext i; exact F.map_comp (a.edge i) (b.edge i)

/-- Full faithfulness retains every vertex comparison and recovers each edge comparison. -/
def changePathsReindexFullyFaithful (hF : F.FullyFaithful) (n : ℕ) :
    (changePathsReindex F n).FullyFaithful where
  preimage a :=
    { vertex := a.vertex
      edge := fun i => hF.preimage (a.edge i)
      source_comm i := by
        rw [hF.map_preimage]
        exact a.source_comm i
      target_comm i := by
        rw [hF.map_preimage]
        exact a.target_comm i }
  map_preimage a := by
    apply GeneralChangePathHom.ext
    · rfl
    · funext i; exact hF.map_preimage (a.edge i)
  preimage_map a := by
    apply GeneralChangePathHom.ext
    · rfl
    · funext i; exact hF.preimage_map (a.edge i)

/-- Every semantic path has a witnessed lift, with the given endpoint
identifications composed with the original edge isomorphisms. -/
instance changePathsReindexIsEquivalence [F.IsEquivalence] (n : ℕ) :
    (changePathsReindex F n).IsEquivalence where
  full := (changePathsReindexFullyFaithful F (Functor.FullyFaithful.ofFullyFaithful F) n).full
  faithful := (changePathsReindexFullyFaithful F (Functor.FullyFaithful.ofFullyFaithful F) n).faithful
  essSurj := ⟨fun x => by
    let e (i : Fin n) := F.objObjPreimageIso (x.edge i)
    let source (i : Fin n) := (Arrow.leftFunc : Arrow C ⥤ C).mapIso (e i).hom.iso
    let target (i : Fin n) := (Arrow.rightFunc : Arrow C ⥤ C).mapIso (e i).hom.iso
    let y : GeneralChangePath F n :=
      { vertex := x.vertex
        edge := fun i => F.objPreimage (x.edge i)
        sourceIso := fun i => x.sourceIso i ≪≫ (source i).symm
        targetIso := fun i => target i ≪≫ x.targetIso i }
    let f : (changePathsReindex F n).obj y ⟶ x :=
      { vertex := fun i => 𝟙 (x.vertex i)
        edge := fun i => (e i).hom
        source_comm i := by
          change 𝟙 _ ≫ (x.sourceIso i).hom =
            ((x.sourceIso i).hom ≫ (source i).inv) ≫ (source i).hom
          rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        target_comm i := by
          change (target i).hom ≫ (x.targetIso i).hom =
            ((target i).hom ≫ (x.targetIso i).hom) ≫ 𝟙 _
          rw [Category.comp_id] }
    exact ⟨y, ⟨asIso f⟩⟩⟩

/-- Both evaluations use the same actual long edge and full comparison. -/
theorem changePathsReindex_toNerve (n : ℕ) :
    changePathsReindex F n ⋙ changePathsToNerve C n = generalPathToChangeNerve C F n := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y a
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  rfl

end SHIGURE.SemanticChanges
