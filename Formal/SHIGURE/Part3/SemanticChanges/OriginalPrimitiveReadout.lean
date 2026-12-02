import Formal.SHIGURE.Part3.SemanticChanges.OriginalPredicateDescent

/-!
# Reading interpreted primitive diagrams on their actual source inputs

Once the written programs have been evaluated, a derivation of totality
allows evaluation on the identity input. The two domain inclusions for a
partial declaration present its value on the displayed guard. These
constructions do not choose a candidate total or partial value arrow.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges

open ActualPrimitivePredicate ProgramTerm

namespace ProgramTerm.StageValue

variable {D : Type*} [Category* D] {X Y Z : D} {s : Sieve X}

/-- Read the computed value on the particular representative of the translated domain. -/
noncomputable def valueOn (p : StageValue X Y) (c : DomainPresentation s) (forward : s ≤ p.domain) :
    (c.mono : D) ⟶ Y :=
  Classical.choose (forward _ c.generic)

/-- The two directions of definedness for a partial declaration make the displayed
guarded graph equal to the original computation on arbitrary generalized inputs. -/
theorem valueOn_graph_iff (p : StageValue X Y) (c : DomainPresentation s)
    (forward : s ≤ p.domain) (backward : p.domain ≤ s) (x : Z ⟶ X) (y : Z ⟶ Y) :
    p.holds x y ↔ StageGraph c.mono (p.valueOn c forward) x y := by
  have hv : p.holds c.mono.arrow (p.valueOn c forward) :=
    Classical.choose_spec (forward _ c.generic)
  constructor
  · intro h
    obtain ⟨k, hk⟩ := c.factor x (backward _ ⟨y, h⟩)
    refine ⟨k, hk, p.functional ?_ h⟩
    rw [← hk]
    exact p.restrict hv k
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    exact p.restrict hv k

end ProgramTerm.StageValue

universe u v w t h d

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable (r : StructureRule.{u,v,w,t,h,d} S C O) (X : S.SortType → C)

/-- The five already evaluated families on the actual inputs of the source declarations. -/
structure PrimitiveStageData where
  total (f : S.Total) : StageValue ((r.input (S.totalArity f).inputs).obj X)
    (r.view.obj (X (S.totalArity f).output))
  quantity (q : S.Quantity) : StageValue ((r.input (S.quantityArity q).inputs).obj X)
    (r.view.obj (X (S.quantityArity q).output))
  relation (s : S.Rel) : Sieve ((r.input (S.relInputs s)).obj X)
  guard (p : S.Partial) : Sieve ((r.input (S.partialArity p).inputs).obj X)
  partialOp (p : S.Partial) : StageValue ((r.input (S.partialArity p).inputs).obj X)
    (r.view.obj (X (S.partialArity p).output))

namespace PrimitiveStageData

variable {r X} (v : PrimitiveStageData r X)

/-- The two totality results, displayed relation and guard, and both domain inclusions for
the evaluated families. The value of every operation will be computed on a generic input. -/
structure Presentations where
  total (f : S.Total) : (v.total f).domain (𝟙 _)
  quantity (q : S.Quantity) : (v.quantity q).domain (𝟙 _)
  relation (s : S.Rel) : StageValue.DomainPresentation (v.relation s)
  guard (p : S.Partial) : StageValue.DomainPresentation (v.guard p)
  forward (p : S.Partial) : v.guard p ≤ (v.partialOp p).domain
  backward (p : S.Partial) : (v.partialOp p).domain ≤ v.guard p

/-- Form the primitive diagram of Construction 7.5 by reading the computed generic values. -/
noncomputable def diagram (c : v.Presentations) : PrimitiveDiagram r X where
  total f := (v.total f).totalValue (c.total f)
  quantity q := (v.quantity q).totalValue (c.quantity q)
  relation s := (c.relation s).mono
  domain p := (c.guard p).mono
  partialValue p := (v.partialOp p).valueOn (c.guard p) (c.forward p)

/-- The primitive calculations of Setting 7.1 against a separately given model diagram.
The named partial domain and value are compared in a single graph at all stages. -/
structure Computes (A : PrimitiveDiagram r X) : Prop where
  total (f : S.Total) : (v.total f).holds (𝟙 _) (A.total f)
  quantity (q : S.Quantity) : (v.quantity q).holds (𝟙 _) (A.quantity q)
  relation (s : S.Rel) {Z : r.Ambient} (x : Z ⟶ _) : v.relation s x ↔ Factors x (A.relation s)
  partialOp (p : S.Partial) {Z : r.Ambient} (x : Z ⟶ _) (y : Z ⟶ _) :
    (v.partialOp p).holds x y ↔ StageGraph (A.domain p) (A.partialValue p) x y

/-- The diagram made from the chosen generic inputs computes the same five families. -/
theorem diagram_computes (c : v.Presentations) : v.Computes (v.diagram c) where
  total f := Classical.choose_spec (c.total f)
  quantity q := Classical.choose_spec (c.quantity q)
  relation s _ x := (c.relation s).mem_iff x
  partialOp p _ x y := (v.partialOp p).valueOn_graph_iff (c.guard p) (c.forward p) (c.backward p) x y

/-- The actual model graph calculation determines the comparison of two displayed
partial domains and their values. -/
private noncomputable def comparison {A B : PrimitiveDiagram r X} (a : v.Computes A) (b : v.Computes B)
    (p : S.Partial) :
    {e : ((A.domain p) : r.Ambient) ≅ ((B.domain p) : r.Ambient) //
      e.hom ≫ (B.domain p).arrow = (A.domain p).arrow ∧
      e.hom ≫ B.partialValue p = A.partialValue p} := by
  let src : AmbientPartial _ _ := ⟨A.domain p, A.partialValue p⟩
  let tar : AmbientPartial _ _ := ⟨B.domain p, B.partialValue p⟩
  exact src.graphExt tar fun _ x y => (a.partialOp p x y).symm.trans (b.partialOp p x y)

/-- Any two independent displays of the same original computations agree. -/
noncomputable def compareDiagrams {A B : PrimitiveDiagram r X} (a : v.Computes A) (b : v.Computes B) :
    PrimitiveDiagramAgreement r A B where
  total f := (v.total f).functional (a.total f) (b.total f)
  quantity q := (v.quantity q).functional (a.quantity q) (b.quantity q)
  relation s := by
    let left : StageValue.DomainPresentation (v.relation s) :=
      ⟨A.relation s, (a.relation s _).mpr ⟨𝟙 _, Category.id_comp _⟩,
        fun x hx => (a.relation s x).mp hx⟩
    let right : StageValue.DomainPresentation (v.relation s) :=
      ⟨B.relation s, (b.relation s _).mpr ⟨𝟙 _, Category.id_comp _⟩,
        fun x hx => (b.relation s x).mp hx⟩
    exact left.identify right
  domain p := ⟨(v.comparison a b p).val, (v.comparison a b p).property.1⟩
  partialValue p := (v.comparison a b p).property.2

/-- Recover the agreement of the actual primitive diagrams from the mode's original
primitive computations, before choosing any source model or comparison map. -/
noncomputable def agreement (c : v.Presentations) {A : PrimitiveDiagram r X} (a : v.Computes A) :
    PrimitiveDiagramAgreement r A (v.diagram c) :=
  v.compareDiagrams a (v.diagram_computes c)

/-- Transport a primitive calculation along a known comparison of the actual structures. -/
theorem computes_of_agreement {A B : PrimitiveDiagram r X} (b : v.Computes B)
    (e : PrimitiveDiagramAgreement r A B) : v.Computes A where
  total f := (e.total f).symm ▸ b.total f
  quantity q := (e.quantity q).symm ▸ b.quantity q
  relation s _ x := by
    apply (b.relation s x).trans
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k ≫ (e.relation s).iso.inv, by
        rw [← (e.relation s).inclusion, Category.assoc, Iso.inv_hom_id_assoc, hk]⟩
    · rintro ⟨k, hk⟩
      exact ⟨k ≫ (e.relation s).iso.hom, by rw [Category.assoc, (e.relation s).inclusion, hk]⟩
  partialOp p _ x y := by
    let left : AmbientPartial _ _ := ⟨A.domain p, A.partialValue p⟩
    let right : AmbientPartial _ _ := ⟨B.domain p, B.partialValue p⟩
    exact (b.partialOp p x y).trans
      (left.stageGraph_congr right (e.domain p).iso (e.domain p).inclusion (e.partialValue p) x y).symm

end PrimitiveStageData

end SHIGURE.SemanticChanges
