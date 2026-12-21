import Formal.SHIGURE.Part7.LocalReconstruction.FixedReconstruction
import Formal.SHIGURE.Part1.ProtocolExamples

/-! # Reconstruction from observations and generators (Example 22.3)

## Implementation notes

Read only the generating quiver, the required path equations and the
fixed observation structure. The Part 1 path induction supplies the
squares for all paths, and descent through their quotient produces a
map over the given observation functor. No inverse adapter is required.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ProtocolTables

open CategoryTheory Protocol

variable {V : Type u} [Quiver.{u} V] {r : HomRel (Paths V)} (O : Generated.Execution r ⥤ Type u)

/-- Local data with the observation sorts and their actions fixed. -/
abbrev Tables := Fixed (Generated.theory r) (observationInclusion V)
  (observationData (Generated.observations O))

/-- Example 22.3. The arrows of the left category are actual natural transformations over O. -/
def modelIso : Cat.of (Protocol O) ≅ Cat.of (Tables O) :=
  Generated.modelIso O ≪≫ Fixed.modelIso _ _ _

variable {O}

/-- Read the state functions of the generators and the readout at each vertex. -/
def read (P : Protocol O) : Tables O := Fixed.read (LawfulAction.toModel (Generated.ofProtocol P))

/-- Assemble every local family to a generating action with all the required path equations. -/
def generators (a : Tables O) : Generated.Actions O := LawfulAction.ofModel a.assemble

/-- The recovered protocol is defined on the quotient of the whole path category. -/
def recover (a : Tables O) : Protocol O := Generated.toProtocol (generators a)

/-- The inverse functor really returns that recovered protocol. -/
theorem recover_eq (a : Tables O) : (modelIso O).inv.toFunctor.obj a = recover a := rfl

/-- A local arrow induces the generator and observation squares in Part 1. -/
def adapter {a b : Tables O} (f : a ⟶ b) : generators a ⟶ generators b :=
  LawfulAction.ofModelHom (Fixed.assembleHom f)

/-- The state map at a vertex is the unique value of the local comparison graph. -/
theorem adapter_state {a b : Tables O} (f : a ⟶ b) (i : V) (x : (generators a).obj.state i) :
    (adapter f).hom.state i x = f.arrow.table.apply (.inl i) x := rfl

/-- Induction on path length extends the two generator conditions to every path. -/
theorem adapter_path {a b : Tables O} (f : a ⟶ b) {i j : V} (p : Quiver.Path i j)
    (x : (generators a).obj.state i) :
    f.arrow.table.apply (.inl j) (Generated.pathValue (generators a).obj p x) =
      Generated.pathValue (generators b).obj p (f.arrow.table.apply (.inl i) x) ∧
    (generators b).obj.observe j
      (Generated.pathValue (generators b).obj p (f.arrow.table.apply (.inl i) x)) =
        O.map ((CategoryTheory.Quotient.functor r).map p) ((generators a).obj.observe i x) := by
  refine ⟨Generated.path_state_comm (adapter f) p x, ?_⟩
  rw [← adapter_state, Generated.path_observe, (adapter f).hom.observe_comm]

/-- Every generating edge can be read directly in the table of a protocol. -/
theorem step_iff (P : Protocol O) {i j : V} (e : i ⟶ j)
    (x : (Generated.action P).state i) (y : (Generated.action P).state j) :
    Primitive.graph (read P).ambient.tables (.total (.step e))
      (Assignment.cons x Assignment.empty) y ↔ P.left.map ((Generated.edges r).map e) x = y :=
  (Generated.action P).toStructure.graph_total_iff (.step e) _ _

/-- The observation map is recovered at each state with the original fixed codomain. -/
theorem observe_iff (P : Protocol O) (i : V) (x : (Generated.action P).state i)
    (y : O.obj ((Generated.edges r).obj i)) :
    Primitive.graph (read P).ambient.tables (.total (.readout i))
      (Assignment.cons x Assignment.empty) y ↔ P.hom.app ((Generated.edges r).obj i) x = y :=
  (Generated.action P).toStructure.graph_total_iff (.readout i) _ _

/-- The complete Hom equivalence includes every adapter. -/
def homEquiv (P Q : Protocol O) : (P ⟶ Q) ≃ (read P ⟶ read Q) :=
  (Cat.equivOfIso (modelIso O)).fullyFaithfulFunctor.homEquiv

/-- The equivalence on Hom reads the original component at every vertex. -/
theorem map_state {P Q : Protocol O} (f : P ⟶ Q) (i : V) (x : (Generated.action P).state i) :
    (homEquiv P Q f).arrow.table.apply (.inl i) x = f.left.app ((Generated.edges r).obj i) x :=
  LocalModel.readHom_apply (LawfulAction.toModelHom (Generated.ofProtocolHom f)).modelHom (.inl i) x

section Loop

open Protocol.LoopEquation

/-- A noninjective adapter on the actual quotient with the one-edge loop equated to identity. -/
def collapse : protocol ⟶ (Over.mk (𝟙 observable) : Protocol observable) :=
  Over.homMk protocol.hom (Category.comp_id _)

/-- Reading and extension recover this very adapter, which identifies the two distinct states. -/
theorem noninjective_adapter :
    (homEquiv _ _).symm (homEquiv _ _ collapse) = collapse ∧
      ¬ Function.Injective ((homEquiv _ _ collapse).arrow.table.apply (.inl Vertex.only)) := by
  refine ⟨Equiv.symm_apply_apply _ _, fun h => Bool.false_ne_true (h (a₁ := false) (a₂ := true) ?_)⟩
  rw [map_state, map_state]
  rfl

/-- An observation square by itself does not impose the equation identifying the loop with identity. -/
theorem flip_rejected :
    Primitive.satisfies (Primitive.read (LoopEquation.action Bool.not).toStructure)
      (observationLaw (V := Vertex) Link.tick) ∧
    ¬ Primitive.satisfies (Primitive.read (LoopEquation.action Bool.not).toStructure)
      (Generated.relationLaw (Quiver.Hom.toPath Link.tick) Quiver.Path.nil) :=
  ⟨(Primitive.satisfies_read _ _).mpr flip_observes,
    fun h => flip_fails_relation ((Primitive.satisfies_read _ _).mp h)⟩

end Loop
end SHIGURE.Reconstruction.ProtocolTables
