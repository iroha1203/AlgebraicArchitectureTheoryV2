import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordPaths

/-! # Transport of original rule witnesses from their primitive strong transformation

The parameter and witness transformation of §8.1 acts by the existing
CoGrothendieck map. The original primitive entry is unchanged, so both endpoint
Law tests and primitive preservation tests are inherited from that same entry.
Only preservation of the separately chosen extra condition is an input.
The admissible-record functor and semantic comparison are constructed here;
they are not supplied as completed path-transport data.
-/

universe u j hj

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport

open CategoryTheory Opposite SHIGURE.SemanticChanges VariableNativeRecords
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {S T : Theory.{u}} {J K : Decorations.{u,j,hj} S T} (a : J ⟶ K)

/-- Transform actual witnesses and all their comparisons by the primitive strong transformation. -/
def rawMap : Raw J ⥤ Raw K := (Pseudofunctor.CoGrothendieck.map a).core

/-- The written interpretation and both original primitive structures are retained verbatim. -/
theorem rawMap_original (x : Raw J) : original K ((rawMap a).obj x) = original J x := rfl

/-- The transformed witness is the actual component of the given strong transformation. -/
theorem rawMap_fiber (x : Raw J) :
    ((rawMap a).obj x).of.fiber = (a.app ⟨op x.of.base⟩).toFunctor.obj x.of.fiber := rfl

/-- Witness comparisons retain the actual χ component of the primitive strong transformation. -/
theorem rawMap_comparison {x y : Raw J} (g : x ⟶ y) :
    ((rawMap a).map g).iso.hom.fiber =
      (a.app ⟨op x.of.base⟩).toFunctor.map g.iso.hom.fiber ≫
        (a.naturality g.iso.hom.base.op.toLoc).hom.toNatTrans.app y.of.fiber := rfl

variable (extra : Raw J → Prop) (extra' : Raw K → Prop)
  (preserveExtra : ∀ x, extra x → extra' ((rawMap a).obj x))

/-- The original independent admission tests generate the admissible-record functor. -/
def ruleMap : Adm J extra ⥤ Adm K extra' :=
  (Q K extra').lift ((Q J extra).ι ⋙ rawMap a) (fun x =>
    ⟨x.property.1, x.property.2.1, x.property.2.2.1, preserveExtra x.obj x.property.2.2.2⟩)

/-- The original witness value is mapped before any path or nerve construction. -/
theorem ruleMap_fiber (x : Adm J extra) :
    ((ruleMap a extra extra' preserveExtra).obj x).obj.of.fiber =
      (a.app ⟨op x.obj.of.base⟩).toFunctor.obj x.obj.of.fiber := rfl

/-- Every original record comparison transports its actual witness square, including χ. -/
theorem ruleMap_comparison {x y : Adm J extra} (g : x ⟶ y) :
    (witnessComparison K ((ruleMap a extra extra' preserveExtra).map g).hom) =
      (a.app ⟨op x.obj.of.base⟩).toFunctor.map (witnessComparison J g.hom) ≫
        (a.naturality g.hom.iso.hom.base.op.toLoc).hom.toNatTrans.app y.obj.of.fiber := rfl

/-- The semantic comparison is generated from the unchanged original entry and its Law proofs. -/
def semanticIso :
    ruleMap a extra extra' preserveExtra ⋙ realChangeFunctor K extra' ≅
      realChangeFunctor J extra ⋙ mapChanges (𝟭 TotalModel) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    apply Core.hom_ext
    apply Arrow.hom_ext
    · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      simp only [Category.comp_id, Category.id_comp]
      rfl
    · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      simp only [Category.comp_id, Category.id_comp]
      rfl)

/-- The generated rule functor and generated semantic comparison act on every path length. -/
def pathMap (n : ℕ) : GeneralChangePath (realChangeFunctor J extra) n ⥤
    GeneralChangePath (realChangeFunctor K extra') n :=
  generalPathMap (realChangeFunctor J extra) (realChangeFunctor K extra') (𝟭 TotalModel)
    (ruleMap a extra extra' preserveExtra) (semanticIso a extra extra' preserveExtra) n

/-- Path vertices remain the actual original total models. -/
theorem pathMap_vertex (n : ℕ) (x : GeneralChangePath (realChangeFunctor J extra) n)
    (k : Fin (n + 1)) : ((pathMap a extra extra' preserveExtra n).obj x).vertex k =
      x.vertex k := rfl

/-- Each path edge retains the original primitive entry with its transformed actual witness. -/
theorem pathMap_edge (n : ℕ) (x : GeneralChangePath (realChangeFunctor J extra) n) (k : Fin n) :
    ((pathMap a extra extra' preserveExtra n).obj x).edge k =
      (ruleMap a extra extra' preserveExtra).obj (x.edge k) := rfl

/-- Evaluation is natural for the constructed action, at all lengths and on all comparisons. -/
theorem pathMap_evaluate (n : ℕ) :
    Nonempty (pathMap a extra extra' preserveExtra n ⋙
      generalPathEvaluate (realChangeFunctor K extra') n ≅
      generalPathEvaluate (realChangeFunctor J extra) n ⋙ mapChanges (𝟭 TotalModel)) :=
  generalPathMap_evaluate _ _ _ _ _ n

end SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport
