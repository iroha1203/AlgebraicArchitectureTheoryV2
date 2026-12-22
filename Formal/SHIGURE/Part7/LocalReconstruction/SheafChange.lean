import Formal.SHIGURE.Part7.LocalReconstruction.SheafReconstruction
import Formal.SHIGURE.Part2.Recovery.CopyingBaseChange

/-! # Restriction of sheaf tables (Theorem 22.2a)

## Implementation notes

On the relative Zariski site, changing coefficients amounts to retaining
the same sections over tests with the composite structural morphism. The
resulting graph and formula evaluations are computed below. We use the
proved category isomorphisms to handle the equalities of endpoints in
the restriction functors. This preserves the original unit and composite
comparisons, including the comparison with declaration restriction.
-/

namespace SHIGURE.Reconstruction

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying

universe u v

noncomputable section

namespace ChangeTables

variable {A B C X Y Z : Cat.{v,u}} (e : A ≅ X) (d : B ≅ Y) (c : C ≅ Z)

/-- Express a given change on the two categories of finite tables. -/
def along (F : A ⥤ B) : X ⥤ Y := e.inv.toFunctor ⋙ F ⋙ d.hom.toFunctor

/-- The complete reading functor commutes with the change. -/
theorem reading (F : A ⥤ B) : e.hom.toFunctor ⋙ along e d F = F ⋙ d.hom.toFunctor :=
  congrArg Cat.Hom.toFunctor (e.hom_inv_id_assoc (F.toCatHom ≫ d.hom))

/-- The corresponding square for assembly. -/
theorem assembly (F : A ⥤ B) : along e d F ⋙ d.inv.toFunctor = e.inv.toFunctor ⋙ F := by
  have h : (e.inv ≫ F.toCatHom ≫ d.hom) ≫ d.inv = e.inv ≫ F.toCatHom := by
    rw [Category.assoc, Category.assoc, d.hom_inv_id]
    rfl
  exact congrArg Cat.Hom.toFunctor h

/-- Pulling along an identity has the original unit comparison. -/
theorem along_id : along e e (𝟭 A) = 𝟭 X :=
  congrArg Cat.Hom.toFunctor e.inv_hom_id

/-- Composing two changes cancels just the middle reading and assembly. -/
theorem along_comp (F : A ⥤ B) (H : B ⥤ C) :
    along e d F ⋙ along d c H = along e c (F ⋙ H) := by
  have h : (e.inv ≫ F.toCatHom ≫ d.hom) ≫ (d.inv ≫ H.toCatHom ≫ c.hom) =
      e.inv ≫ F.toCatHom ≫ H.toCatHom ≫ c.hom := by
    rw [Category.assoc, Category.assoc, d.hom_inv_id_assoc]
  exact congrArg Cat.Hom.toFunctor h

/-- Restrict both sides of a comparison, retaining its actual components. -/
def alongIso {F H : A ⥤ B} (α : F ≅ H) : along e d F ≅ along e d H :=
  Functor.isoWhiskerLeft e.inv.toFunctor (Functor.isoWhiskerRight α d.hom.toFunctor)

end ChangeTables

namespace SheafTables.Diagram

section Point

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C} {σ : Signature.{u}}

/-- Evaluation at a specified sort and test detects the section components
of an assembled structure morphism. -/
def evaluation (J : GrothendieckTopology C) (s : σ.SortType) (U : Cᵒᵖ) :
    SheafStructure σ J ⥤ Type u where
  obj A := (A.carrier s).val.obj U
  map f := (f.onSort s).val.app U
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pointwise graph evaluation removes the two endpoint transports of reading. -/
theorem reading_value {M N : SheafStructure σ J} (f : M ⟶ N) (s : σ.SortType) (U : Cᵒᵖ)
    (x : (M.carrier s).val.obj U) :
    SheafGraph.value (((reading σ J).map f).val s) U x = (f.onSort s).val.app U x := by
  let E := evaluation (σ := σ) J s U
  have h := congrArg E.map (assembly_reading_map f)
  rw [E.map_comp, E.map_comp, eqToHom_map, eqToHom_map] at h
  change _ = 𝟙 (E.obj M) ≫ E.map f ≫ 𝟙 (E.obj N) at h
  rw [Category.id_comp, Category.comp_id] at h
  exact congrArg (fun g => g x) h

/-- Changing a structure by equality transports exactly the satisfying assignments. -/
theorem formula_heq {M N : SheafStructure σ J} (h : M = N) {Γ : List σ.SortType}
    (p : Formula σ Γ) (U : Cᵒᵖ) (x : (sheafTuple M.carrier Γ).val.obj U)
    (y : (sheafTuple N.carrier Γ).val.obj U) (hxy : HEq x y) :
    x ∈ (M.interpretFormula p).carrier.obj U ↔
      y ∈ (N.interpretFormula p).carrier.obj U := by
  subst N
  cases eq_of_heq hxy
  rfl

/-- Each section of the original structure satisfies exactly the formulas
read by the singleton tables with their covering clauses. -/
theorem read_formula (M : SheafStructure σ J) {Γ : List σ.SortType} (p : Formula σ Γ)
    (U : Cᵒᵖ) (x : (sheafTuple M.carrier Γ).val.obj U) :
    (read M).formula p U x ↔ x ∈ (M.interpretFormula p).carrier.obj U := by
  refine ((read M).formula_iff p U x).trans ?_
  exact formula_heq (assemble_read M) p U x x HEq.rfl

end Point

variable {X Y Z : Scheme.{u}} {σ τ : Signature.{u}}

/-- A table on the large test site of a base scheme. -/
abbrev Relative (σ : Signature.{u}) (X : Scheme.{u}) := Diagram σ (Scheme.zariskiTopology.over X)

/-- Pull back all primitive tables and graph arrows along the structural morphism. -/
def pull (σ : Signature.{u}) (g : Y ⟶ X) : Relative σ X ⥤ Relative σ Y :=
  ChangeTables.along (iso σ _) (iso σ _) (restrictStructureFunctor σ g)

/-- Reading before or after base change gives the same functor. -/
theorem reading_pull (σ : Signature.{u}) (g : Y ⟶ X) :
    reading σ _ ⋙ pull σ g = restrictStructureFunctor σ g ⋙ reading σ _ :=
  ChangeTables.reading _ _ _

/-- Assembly commutes with the same change on every structure map. -/
theorem pull_assembly (σ : Signature.{u}) (g : Y ⟶ X) :
    pull σ g ⋙ assembly σ _ = assembly σ _ ⋙ restrictStructureFunctor σ g :=
  ChangeTables.assembly _ _ _

/-- The unit comparison acts by identity on all tables. -/
theorem pull_id (σ : Signature.{u}) (X : Scheme.{u}) : pull σ (𝟙 X) = 𝟭 _ := by
  rw [pull, restrictStructureFunctor_id]
  exact ChangeTables.along_id _

/-- The table compositor is the one obtained by changing structural maps in two steps. -/
theorem pull_comp (σ : Signature.{u}) (f : Y ⟶ X) (g : Z ⟶ Y) :
    pull σ f ⋙ pull σ g = pull σ (g ≫ f) := by
  rw [pull, pull, pull, ChangeTables.along_comp, restrictStructureFunctor_comp]

/-- The whole section structure is unchanged on the test with composite structural map. -/
theorem pull_sections (f : Y ⟶ X) (A : Relative σ X) (U : (Over Y)ᵒᵖ) :
    ((pull σ f).obj A).assemble.sections U =
      A.assemble.sections ((Over.map f).op.obj U) := by
  change (read (restrictStructure f A.assemble)).assemble.sections U = _
  rw [assemble_read]
  rfl

/-- Local disjunction and local witnesses also restrict along the given test map. -/
theorem pull_formula (f : Y ⟶ X) (A : Relative σ X) {Γ : List σ.SortType}
    (p : Formula σ Γ) (U : Over Y)
    (x : A.Sections Γ (op ((Over.map f).obj U))) :
    ((pull σ f).obj A).formula p (op U) x ↔ A.formula p (op ((Over.map f).obj U)) x :=
  (read_formula (restrictStructure f A.assemble) p _ x).trans
    ((mem_restrictFormula_iff f A.assemble p U x).trans (A.formula_iff _ _ _).symm)

/-- A comparison on a new test uses the very same graph output. -/
theorem pull_value (f : Y ⟶ X) {A B : Relative σ X} (d : A ⟶ B) (s : σ.SortType)
    (U : (Over Y)ᵒᵖ) (x : (A.carrier s).val.obj ((Over.map f).op.obj U)) :
    SheafGraph.value (((pull σ f).map d).val s) U x =
      SheafGraph.value (d.val s) ((Over.map f).op.obj U) x :=
  reading_value (restrictStructureMap f (assembleHom d)) s U x

/-- Declaration restriction, retaining the existing sorts and retyped primitives. -/
def reduct (X : Scheme.{u}) (n : SignatureNames σ τ) : Relative τ X ⥤ Relative σ X :=
  ChangeTables.along (iso τ _) (iso σ _) (restrictDeclarationsFunctor X n)

/-- On all section structures this is just the original signature reduct. -/
theorem reduct_sections (n : SignatureNames σ τ) (A : Relative τ X) (U : (Over X)ᵒᵖ) :
    ((reduct X n).obj A).assemble.sections U = n.restrict (A.assemble.sections U) := by
  change (read (restrictDeclarations n A.assemble)).assemble.sections U = _
  rw [assemble_read]
  exact restrictDeclarations_sections n _ _

/-- Primitive occurrences and their positive formulas are retyped along
the original declaration restriction. -/
theorem reduct_formula (n : SignatureNames σ τ) (A : Relative τ X) {Γ : List σ.SortType}
    (p : Formula σ Γ) (U : (Over X)ᵒᵖ) (x : ((reduct X n).obj A).Sections Γ U) :
    ((reduct X n).obj A).formula p U x ↔
      A.formula (n.formula p) U ((renameTuple n.onSort A.carrier Γ).val.app U x) :=
  (read_formula (restrictDeclarations n A.assemble) p _ x).trans
    ((restrictDeclarations_formula_iff n A.assemble p U x).trans (A.formula_iff _ _ _).symm)

/-- Both orders of coefficient and vocabulary restriction use the original
comparison on sheaf structures. -/
def reductChange (f : Y ⟶ X) (n : SignatureNames σ τ) :
    reduct X n ⋙ pull σ f ≅ pull τ f ⋙ reduct Y n :=
  eqToIso (ChangeTables.along_comp (iso τ _) (iso σ _) (iso σ _)
    (restrictDeclarationsFunctor X n) (restrictStructureFunctor σ f)) ≪≫
  ChangeTables.alongIso _ _ (restrictDeclarations_changeIso f n) ≪≫
  (eqToIso (ChangeTables.along_comp (iso τ _) (iso τ _) (iso σ _)
    (restrictStructureFunctor τ f) (restrictDeclarationsFunctor Y n))).symm

end SheafTables.Diagram

end

end SHIGURE.Reconstruction
