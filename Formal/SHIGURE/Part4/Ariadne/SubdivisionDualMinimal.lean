import Formal.SHIGURE.Part4.Ariadne.SubdivisionDualSupport
import Formal.SHIGURE.Part4.Ariadne.TransversalMinimal
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeFinite

/-! # Minimal permissions after subdivision in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (L : Layout K) (h : e ∈ L.always)

open Transversal

/-- All permissions on the subdivided system come from the original
candidate index set, including the empty set. -/
theorem scope_surjective : Function.Surjective (scope e L h) := by
  intro U
  exact ⟨candidate e L h ⁻¹' U, Set.image_preimage_eq U (candidate e L h).surjective⟩

/-- Hitting every support is invariant, independently of the choice
of representatives for the detecting functionals. -/
theorem transversal_iff {H : Frame K R} (hf : L.P.Fixed H) (S : Set L.Candidate) :
    scope e L h S ∈ transversals
      (family k (layout e L) F.selection (F.linear k lin) ((F.fixed_iff H L.P).mpr hf)) ↔
    S ∈ transversals (family k L R lin hf) := by
  rw [F.dual_family k lin L h hf]
  constructor
  · intro hit T ht
    obtain ⟨_, ⟨a, ha, rfl⟩, hb⟩ := hit _ (Set.mem_image_of_mem (scope e L h) ht)
    exact ⟨a, ha, (mem_scope e L h T a).mp hb⟩
  · rintro hit _ ⟨T, ht, rfl⟩
    obtain ⟨a, ha, hb⟩ := hit T ht
    exact ⟨candidate e L h a, (mem_scope e L h S a).mpr ha, (mem_scope e L h T a).mpr hb⟩

/-- Minimality here compares all subsets, not their cardinalities. -/
theorem minimal_transversal {H : Frame K R} (hf : L.P.Fixed H) (S : Set L.Candidate) :
    Minimal (fun U => U ∈ transversals
      (family k (layout e L) F.selection (F.linear k lin) ((F.fixed_iff H L.P).mpr hf))) (scope e L h S) ↔
    Minimal (fun U => U ∈ transversals (family k L R lin hf)) S := by
  have mono (A B : Set L.Candidate) : scope e L h A ⊆ scope e L h B ↔ A ⊆ B :=
    ⟨fun sub a ha => (mem_scope e L h B a).mp
      (sub ((mem_scope e L h A a).mpr ha)), scope_mono e L h⟩
  have hit := F.transversal_iff k lin L h hf
  constructor
  · intro hs
    exact ⟨(hit S).mp hs.1, fun {T} ht sub =>
      (mono S T).mp (hs.2 ((hit T).mpr ht) ((mono T S).mpr sub))⟩
  · intro hs
    refine ⟨(hit S).mpr hs.1, ?_⟩
    intro U
    obtain ⟨T, rfl⟩ := scope_surjective L h U
    exact fun ht sub => (mono S T).mpr (hs.2 ((hit T).mp ht) ((mono T S).mp sub))

include lin in
/-- Theorem 11.12. Transfer the result on supports to the actual
repair groupoids of the two finite presentations. -/
theorem minimal_repair {H : Frame K R} (hf : L.P.Fixed H) (fin : K.IsFinite)
    (S : Set L.Candidate) :
    Minimal (fun U => Nonempty (Repair (F.frame H) (layout e L) U)) (scope e L h S) ↔
    Minimal (fun U => Nonempty (Repair H L U)) S := by
  rw [Transversal.minimal_iff k (layout e L) F.selection (F.linear k lin) ((F.fixed_iff H L.P).mpr hf)
    (shape_finite e fin), Transversal.minimal_iff k L R lin hf fin]
  exact F.minimal_transversal k lin L h hf S

end Factor

end SHIGURE.Ariadne.Subdivision
