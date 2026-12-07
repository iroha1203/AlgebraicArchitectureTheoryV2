import Formal.SHIGURE.Part1.OperationWords
import Formal.SHIGURE.Part3.ConstrainedChanges.StateTransport

/-! # Arbitrary state transport along an actual interpreted model arrow

Theorem 8.16 is applied to the original Part I word and its actual translated
term, including strict binders. The missing edge is a function satisfying the
triangle equation; it is not required to preserve operations. Domain reflection
is used only for the separate executability equivalence.
-/

universe u v

namespace SHIGURE.ConstrainedChanges.NativeModelTransport

open CategoryTheory

variable {S T : Theory.{u}} {i : Interpretation S T}
  {A : Model S} {B : Model T} (h : A ⟶ i.pullback.obj B)
  {s t : S.signature.SortType}
  (D : Set (B.obj.carrier (i.onSort s)))
  (m : D → A.obj.carrier s) (hm : ∀ x, h.hom.onSort s (m x) = x.val)

/-- The actual model arrow and an arbitrary lift form a subset-domain transport. -/
def stateTransport : StateTransportGroupoid (Type u) := by
  let inc : (D : Type u) ⟶ (B.obj.carrier (i.onSort s) : Type u) :=
    asHom (Subtype.val : D → B.obj.carrier (i.onSort s))
  letI : Mono inc := (mono_iff_injective inc).2 Subtype.val_injective
  exact subsetTransportObj (C := Type u) (D := (D : Type u))
    (X₀ := B.obj.carrier (i.onSort s)) (X₁ := A.obj.carrier s)
    (asHom (h.hom.onSort s)) inc
    ⟨asHom m, by ext x; exact hm x⟩

/-- The groupoid object retains exactly the given lift, not a selected section. -/
@[simp] theorem stateTransport_map (x : D) :
    (stateTransport h D m hm).of.obj.transport.map x = m x := rfl

include h hm

/-- Theorem 8.16: an executable lifted original word has its actual translated domain. -/
theorem word_dom (w : OperationWord S.signature s t) (x : D)
    (hx : m x ∈ w.domain A.obj) : x.val ∈ w.translatedDomain i B.obj := by
  have mem := w.translated_domain_image_subset i B.obj B.property h.hom ⟨m x, hx, rfl⟩
  simpa only [hm x] using mem

/-- The value graph of the original replacement term records the transported result. -/
theorem word_evaluates (w : OperationWord S.signature s t) (x : D)
    (hx : m x ∈ w.domain A.obj) :
    (i.translation.term w.term).Evaluates B.obj (Assignment.cons x.val Assignment.empty)
      (h.hom.onSort t ((w.eval A.obj (m x)).get hx)) := by
  have ev := w.evaluates_map h.hom (w.evaluates_get A.obj (m x) hx)
  have tr := (w.translated_evaluates_iff i B.obj B.property
    (h.hom.onSort s (m x)) (h.hom.onSort t ((w.eval A.obj (m x)).get hx))).1 ev
  simpa only [hm x] using tr

/-- Theorem 8.16: all observations commute after the given arbitrary lift. -/
theorem word_observation (w : OperationWord S.signature s t) (x : D)
    (hx : m x ∈ w.domain A.obj) {O : Type v}
    (oA : A.obj.carrier t → O) (oB : B.obj.carrier (i.onSort t) → O)
    (observes : ∀ y, oB (h.hom.onSort t y) = oA y) :
    oB ((w.translatedEval i B.obj x.val).get (word_dom h D m hm w x hx)) =
      oA ((w.eval A.obj (m x)).get hx) := by
  have result := w.translated_observation_comm i B.obj B.property h.hom oA oB observes (m x) hx
  simpa only [hm x] using result

/-- Reflection is precisely the extra hypothesis for automatic lifted executability. -/
theorem word_dom_iff (reflects : h.hom.ReflectsDomains)
    (w : OperationWord S.signature s t) (x : D) :
    m x ∈ w.domain A.obj ↔ x.val ∈ w.translatedDomain i B.obj := by
  rw [w.translated_domain_eq_preimage i B.obj B.property h.hom reflects]
  change h.hom.onSort s (m x) ∈ w.translatedDomain i B.obj ↔
    x.val ∈ w.translatedDomain i B.obj
  rw [hm x]

end SHIGURE.ConstrainedChanges.NativeModelTransport
