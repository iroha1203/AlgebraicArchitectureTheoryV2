import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.FiberComparison

/-! # Sections on the base and on any restriction or intersection

Section 20.5, the comparison after Problem 20.12.

## Implementation notes

For a diagram of inputs, an identified section is a diagram of solutions
together with a natural identification of its projection with that diagram.
This is a marked fiber in functor categories, so the result acts on both
objects and comparisons of sections. The identity diagram gives global
sections. Any inclusion of a patch or an overlap gives local sections.
-/

universe c c' u j d d' v k

noncomputable section

namespace SHIGURE.SolutionFamily.Sections

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

variable {C : Type c} [Category.{d} C] {C' : Type c'} [Category.{d'} C']
  {U : Type u} [Category.{v} U] {J : Type j} [Category.{k} J]
  {p : C ⥤ U} {p' : C' ⥤ U} (L : C ⥤ C') (e : L ⋙ p' ≅ p)

/-- Sections with a specified identification over the input diagram. -/
abbrev Over (p : C ⥤ U) (b : J ⥤ U) :=
  EndpointFiber ((Functor.whiskeringRight J C U).obj p) b

/-- Whiskering the given comparison over the inputs, naturally in
the diagram of solutions. -/
def diagramIso :
    (Functor.whiskeringRight J C C').obj L ⋙ (Functor.whiskeringRight J C' U).obj p' ≅
    (Functor.whiskeringRight J C U).obj p :=
  NatIso.ofComponents
    (fun s => Functor.associator s L p' ≪≫ Functor.isoWhiskerLeft s e)
    (by
      intro s t f
      ext j
      simpa using e.hom.naturality (f.app j))

variable (b : J ⥤ U)

/-- Transport over the actual diagram, retaining the input comparison. -/
def transport : Over p b ⥤ Over p' b :=
  compareFiber ((Functor.whiskeringRight J C C').obj L) (diagramIso L e) b

/-- Each local solution is sent to its image under the original functor. -/
theorem transport_obj (x : Over p b) :
    ((transport L e b).obj x).fst = x.fst ⋙ L := rfl

/-- The identification on each index includes the specified base comparison. -/
theorem transport_identification (x : Over p b) (j : J) :
    ((transport L e b).obj x).iso.hom.app j =
      e.hom.app (x.fst.obj j) ≫ x.iso.hom.app j := by
  unfold transport
  rw [compareFiber_iso]
  simp [diagramIso]
  exact Category.id_comp _

/-- The comparison on a patch or overlap is the image of its actual arrow. -/
theorem transport_map {x y : Over p b} (f : x ⟶ y) (j : J) :
    ((transport L e b).map f).fst.app j = L.map (f.fst.app j) := rfl

variable [L.IsEquivalence]

/-- Equivalences over the inputs compare sections up to the two natural
isomorphisms of the round trips. -/
def equivalence : Over p b ≌ Over p' b := by
  letI : (transport L e b).IsEquivalence :=
    compareFiber_equivalence ((Functor.whiskeringRight J C C').obj L) (diagramIso L e) b
  exact (transport L e b).asEquivalence

/-- The forward functor of the equivalence is the specified transport. -/
theorem equivalence_functor : (equivalence L e b).functor = transport L e b := rfl

include e in
/-- Local or global existence is preserved and reflected. -/
theorem nonempty_iff : Nonempty (Over p b) ↔ Nonempty (Over p' b) :=
  ⟨Nonempty.map (equivalence L e b).functor.obj,
    Nonempty.map (equivalence L e b).inverse.obj⟩

end SHIGURE.SolutionFamily.Sections
