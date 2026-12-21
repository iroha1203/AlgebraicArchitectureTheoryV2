import Formal.SHIGURE.Part7.LocalReconstruction.TranslationEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Local pullback on the quotient category of theories (§22.2)

## Implementation notes

First evaluate a particular interpretation, including terms for its
operation symbols and formulas for its predicates. The calculation on
arrows is pointwise reindexing. The comparison with native pullback then
supplies independence of the presentation of the interpretation and the
strict identity and composition equations on the quotient of Chapter 2.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Translated

open CategoryTheory Opposite

variable {S T U : Theory.{u}}

/-- An arrow of tables is pulled back at precisely the translated sorts. -/
def pullMap (i : Interpretation S T) {b c : LocalModel T} (f : b ⟶ c) :
    pull i b ⟶ pull i c :=
  eqToHom (pull_eq i b) ≫ LocalModel.readHom (i.pullback.map (LocalModel.assembleHom f)) ≫
    eqToHom (pull_eq i c).symm

/-- No equality transport changes the selected output of a comparison graph. -/
theorem pullMap_apply (i : Interpretation S T) {b c : LocalModel T} (f : b ⟶ c)
    (s : S.signature.SortType) (x : b.carrier (i.onSort s)) :
    (pullMap i f).table.apply s x = f.table.apply (i.onSort s) x := by
  rw [pullMap, LocalModel.comp_apply, LocalModel.comp_apply, LocalModel.eqToHom_apply,
    LocalModel.eqToHom_apply, LocalModel.readHom_apply]
  rfl

/-- Pulling back a local morphism preserves every graph bit at the reindexed sort. -/
theorem pullMap_graph (i : Interpretation S T) {b c : LocalModel T} (f : b ⟶ c)
    (s : S.signature.SortType) (x y) :
    (pullMap i f).table.graph s x y ↔ f.table.graph (i.onSort s) x y := by
  rw [MapTable.graph_iff, MapTable.graph_iff, pullMap_apply]

/-- Pullback functor defined on the explicitly evaluated local objects. -/
def along (i : Interpretation S T) : LocalModel T ⥤ LocalModel S where
  obj := pull i
  map := pullMap i
  map_id _ := LocalModel.hom_ext fun s x => by
    rw [pullMap_apply, LocalModel.id_apply, LocalModel.id_apply]
  map_comp f g := LocalModel.hom_ext fun s x => by
    rw [pullMap_apply, LocalModel.comp_apply, LocalModel.comp_apply,
      pullMap_apply, pullMap_apply]

/-- Equality of the two routes, including on arbitrary local arrows. -/
theorem along_eq (i : Interpretation S T) :
    along i = LocalModel.assembly T ⋙ i.pullback ⋙ LocalModel.reading S := by
  refine CategoryTheory.Functor.ext (pull_eq i) ?_
  intro b c f
  rfl

/-- The quotient is by equivalence of interpretations, without choices of representatives. -/
def pullback (f : S ⟶ T) : LocalModel T ⥤ LocalModel S :=
  Quotient.lift along (by
    intro i j h
    rw [along_eq, along_eq, Interpretation.pullback_eq_of_equivalent h]) f

/-- The map at a representative is exactly the translation of the primitive data. -/
theorem pullback_of (i : Interpretation S T) :
    pullback (Theory.ofInterpretation i) = along i := rfl

/-- Compute a theory arrow in terms of native assembly and reading. -/
theorem pullback_eq (f : S ⟶ T) :
    pullback f = LocalModel.assembly T ⋙ Theory.modelPullback f ⋙ LocalModel.reading S :=
  Quotient.inductionOn f along_eq

/-- The assembly square is a strict comparison of the pullback functors. -/
theorem assembly_square (f : S ⟶ T) :
    pullback f ⋙ LocalModel.assembly S = LocalModel.assembly T ⋙ Theory.modelPullback f := by
  rw [pullback_eq, Functor.assoc, Functor.assoc, LocalModel.reading_assembly, Functor.comp_id]

/-- The reading square is inverse to assembly on the same quotient arrow. -/
theorem reading_square (f : S ⟶ T) :
    Theory.modelPullback f ⋙ LocalModel.reading S = LocalModel.reading T ⋙ pullback f := by
  rw [pullback_eq, ← Functor.assoc, LocalModel.reading_assembly, Functor.id_comp]

/-- The unit of the interpretation category acts as the identity. -/
theorem pullback_id (T : Theory.{u}) : pullback (𝟙 T) = 𝟭 _ := by
  rw [pullback_eq, Theory.modelPullback_id, Functor.id_comp, LocalModel.assembly_reading]

/-- Translation of a composite is the iterated local pullback. -/
theorem pullback_comp (f : S ⟶ T) (g : T ⟶ U) :
    pullback (f ≫ g) = pullback g ⋙ pullback f := by
  rw [pullback_eq, Theory.modelPullback_comp, Functor.assoc,
    pullback_eq f, ← Functor.assoc (pullback g), assembly_square, Functor.assoc]

/-- The independently specified table categories on the actual base of Setting 7.1. -/
def semantics : Theory.{u}ᵒᵖ ⥤ Cat.{u,u+1} where
  obj T := Cat.of (LocalModel T.unop)
  map f := (pullback f.unop).toCatHom
  map_id X := Cat.ext (pullback_id X.unop)
  map_comp f g := Cat.ext (pullback_comp g.unop f.unop)

/-- Theorem 22.2 is natural also in nonliteral interpretation arrows. -/
def comparison : Theory.modelSemantics.{u} ≅ semantics :=
  NatIso.ofComponents (fun T => LocalModel.modelIso T.unop)
    (fun f => Cat.ext (reading_square f.unop))

/-- The local total category retains the theory component in each Hom. -/
abbrev Total := SemanticChanges.TotalCategory (semantics.{u}).toPseudoFunctor'

/-- Local total arrows consist of the given theory arrow and a local comparison
whose target uses the translated primitive terms and formulas. -/
def pair {A B : Total.{u}} (f : A.base ⟶ B.base)
    (h : A.fiber ⟶ (pullback f).obj B.fiber) : A ⟶ B := ⟨f, h⟩

/-- On a composite the second table is pulled back before relational composition. -/
theorem comp {A B C : Total.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).base = f.base ≫ g.base ∧
    (f ≫ g).fiber = f.fiber ≫ (pullback f.base).map g.fiber ≫
      eqToHom (Functor.congr_obj (pullback_comp f.base g.base) C.fiber).symm := by
  refine ⟨rfl, ?_⟩
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
  rfl

end SHIGURE.Reconstruction.Translated
