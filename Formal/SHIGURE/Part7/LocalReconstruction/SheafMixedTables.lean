import Formal.SHIGURE.Part7.LocalReconstruction.MixedTables
import Formal.SHIGURE.Part7.LocalReconstruction.SheafStructureMaps

/-! # Mixed test queries in the sheaf presentation (Theorem 22.2a)

## Implementation notes

The transport tables allow joint queries for several sorts, test arrows
and inputs. The membership part of a primitive table mixes relation and
domain slots. After imposing these membership tests, one graph table can
mix total, partial and quantity slots, with the partial inputs restricted
to the indicated domains. Finally a single mixed arrow table retains all
primitive preservation equations at every test.
-/

namespace SHIGURE.Reconstruction.SheafTables

open CategoryTheory Opposite

universe u v w z

noncomputable section

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  {I : Type z} {σ : Signature.{u}}

/-- A single graph on all sorts and all test arrows, with both transport equations. -/
abbrev MixedTransport (X : I → Cᵒᵖ → Type u) :=
  {d : MapTable.Mixed (J := fun _ : I => ArrowIndex C)
       (fun i a => X i a.1) (fun i a => X i a.2.1) //
    ∀ i, (∀ (U : Cᵒᵖ) (x : X i U), d.apply ⟨i, U, U, 𝟙 U⟩ x = x) ∧
      ∀ {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (x : X i U),
        d.apply ⟨i, U, W, f ≫ g⟩ x = d.apply ⟨i, V, W, g⟩ (d.apply ⟨i, U, V, f⟩ x)}

/-- Sorting transport queries into separate tables loses no mixed answers. -/
def mixedTransport (X : I → Cᵒᵖ → Type u) : (∀ i, Transport (X i)) ≃ MixedTransport X where
  toFun a := ⟨MapTable.merge fun i => (a i).table, fun i => ⟨(a i).unit, (a i).comp⟩⟩
  invFun d i := ⟨MapTable.block d.val i, (d.property i).1, (d.property i).2⟩
  left_inv _ := funext fun _ => Transport.ext fun _ _ => rfl
  right_inv _ := Subtype.ext (MapTable.ext fun _ _ => rfl)

/-- A single graph table for all sheaf maps in the family. -/
abbrev MixedGraphs (F G : I → Sheaf J (Type u)) :=
  {d : MapTable.Mixed (J := fun _ : I => Cᵒᵖ) (fun i => (F i).val.obj) (fun i => (G i).val.obj) //
    ∀ i, ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (x : (F i).val.obj U),
      d.apply ⟨i, V⟩ ((F i).val.map f x) = (G i).val.map f (d.apply ⟨i, U⟩ x)}

/-- Naturality for each map is precisely the mixed graph condition. -/
def mixedGraphs (F G : I → Sheaf J (Type u)) :
    (∀ i, SheafGraph (F i) (G i)) ≃ MixedGraphs F G :=
  MapTable.mixedSubtype (J := fun _ : I => Cᵒᵖ)
    (X := fun i => (F i).val.obj) (Y := fun i => (G i).val.obj)
    fun i d => ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (x : (F i).val.obj U),
      d.apply V ((F i).val.map f x) = (G i).val.map f (d.apply U x)

/-- Mixed membership queries with locality and forward transport at every block. -/
abbrev MixedMembership (F : I → Sheaf J (Type u)) :=
  {d : Tables.Mixed (J := fun i : I => Σ U, (F i).val.obj U) (fun _ _ => Prop) //
    ∀ i, LocalMembership (F := F i) (Tables.block d i)}

/-- The independent subsheaf tests recover all mixed membership entries. -/
def mixedMembership (F : I → Sheaf J (Type u)) :
    (∀ i, Subtable (F i)) ≃ MixedMembership F :=
  Tables.mixedSubtype (J := fun i : I => Σ U, (F i).val.obj U) (V := fun _ _ => Prop)
    (fun i => LocalMembership (F := F i))

section Primitives

variable (X : σ.SortType → Sheaf J (Type u))

/-- The membership tables before choosing any operation graphs. -/
abbrev Predicates :=
  (∀ r : σ.Rel, Subtable (sheafTuple X (σ.relInputs r))) ×
  (∀ p : σ.Partial, Subtable (sheafTuple X (σ.partialArity p).inputs))

/-- Group relation and partial domain slots on their respective inputs. -/
def predicateInputs : σ.Rel ⊕ σ.Partial → Sheaf J (Type u) :=
  Sum.elim (fun r => sheafTuple X (σ.relInputs r))
    (fun p => sheafTuple X (σ.partialArity p).inputs)

/-- The combined membership table imposes the original local tests. -/
def predicateEquiv : Predicates X ≃ MixedMembership (predicateInputs X) :=
  (Equiv.sumPiEquivProdPi (fun i => Subtable (predicateInputs X i))).symm.trans
    (mixedMembership (predicateInputs X))

/-- The arity of the combined graph uses the partial domain whenever specified. -/
def graphInputs (d : Predicates X) : σ.Total ⊕ σ.Partial ⊕ σ.Quantity → Sheaf J (Type u) :=
  Sum.elim (fun f => sheafTuple X (σ.totalArity f).inputs)
    (Sum.elim (fun p => (Subtable.assemble (d.2 p)).toSheaf)
      (fun q => sheafTuple X (σ.quantityArity q).inputs))

/-- The three kinds of primitive outputs in a mixed graph. -/
def graphOutputs : σ.Total ⊕ σ.Partial ⊕ σ.Quantity → Sheaf J (Type u) :=
  Sum.elim (fun f => X (σ.totalArity f).output)
    (Sum.elim (fun p => X (σ.partialArity p).output) (fun q => X (σ.quantityArity q).output))

/-- A product form keeping the graph type dependent on the domains. -/
abbrev Operations (d : Predicates X) :=
  (∀ f : σ.Total, SheafGraph (sheafTuple X (σ.totalArity f).inputs) (X (σ.totalArity f).output)) ×
  (∀ p : σ.Partial, SheafGraph (Subtable.assemble (d.2 p)).toSheaf (X (σ.partialArity p).output)) ×
  (∀ q : σ.Quantity, SheafGraph (sheafTuple X (σ.quantityArity q).inputs)
    (X (σ.quantityArity q).output))

/-- Group primitive memberships before their operation graphs. -/
def regroup : Entries (σ := σ) X ≃ Σ d : Predicates X, Operations X d where
  toFun e := ⟨⟨e.2.1, fun p => (e.2.2.1 p).1⟩, e.1, fun p => (e.2.2.1 p).2, e.2.2.2⟩
  invFun d := ⟨d.2.1, d.1.1, fun p => ⟨d.1.2 p, d.2.2.1 p⟩, d.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restricting the graph names to each kind of operation is reversible. -/
def operationEquiv (d : Predicates X) : Operations X d ≃ MixedGraphs (graphInputs X d) (graphOutputs X) :=
  let F := fun i => SheafGraph (graphInputs X d i) (graphOutputs X i)
  (Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi (fun i => F (.inr i))).symm).trans
    ((Equiv.sumPiEquivProdPi F).symm.trans (mixedGraphs _ _))

/-- Theorem 22.2a. All test and primitive indices can occur together on
arbitrary finite supports at the membership stage and at the graph stage. -/
def mixedEntries : Entries (σ := σ) X ≃
    Σ d : MixedMembership (predicateInputs X),
      MixedGraphs (graphInputs X ((predicateEquiv X).symm d)) (graphOutputs X) :=
  (regroup X).trans (Equiv.sigmaCongr (predicateEquiv X) fun d => by
    rw [Equiv.symm_apply_apply]
    exact operationEquiv X d)

end Primitives

/-- All mixed comparison queries, with the original primitive equations
checked after restricting the graph to its individual sorts. -/
def mixedArrow (A B : Diagram σ J) :
    (A ⟶ B) ≃ {d : MixedGraphs A.carrier B.carrier //
      Diagram.Compatible ((mixedGraphs A.carrier B.carrier).symm d)} :=
  Equiv.subtypeEquiv (mixedGraphs A.carrier B.carrier)
    (fun d => by rw [Equiv.symm_apply_apply])

end

end SHIGURE.Reconstruction.SheafTables
