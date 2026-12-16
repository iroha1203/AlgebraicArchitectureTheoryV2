import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueConditions

/-!
# Preservation and reflection of supported Laws in Theorem 10.3

Restriction to a support through a patch gives the same reduct as direct
restriction. Reflection uses a possibly different patch for each condition,
chosen to contain all its references as in Setting 10.1.
-/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t r
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable {R : Rules.{u,v,w,t} P C} {U : DeclarationContext P} {J : Type r}
  (L : J → Condition R) (K : DeclarationCover U)

/-- Restrict the model isomorphism to each support to transport its test. -/
theorem accepts_of_iso {A B : Model R U} (e : A ≅ B) :
    accepts L U A → accepts L U B :=
  fun a j h => (L j).invariant ((res R h).mapIso e) (a j h)

/-- An isomorphism of descent data transports every test on every patch. -/
theorem locally_of_iso {D E : Inclusion.Data (presheaf R) K.piece} (e : D ≅ E) :
    acceptsLocally L K D → acceptsLocally L K E := by
  intro a i
  let p := Inclusion.Data.project (F := presheaf R) (U := K.piece) i
  exact accepts_of_iso L (U := K.piece i) (p.mapIso e) (a i)

/-- The chosen identification with the local data compares the evaluation
of an individual Law on any patch carrying its entire support. -/
theorem test_iff_of_iso (A : Model R U) (D : Inclusion.Data (presheaf R) K.piece)
    (e : (comparison R K).obj A ≅ D) (i : K.Index) (j : J)
    (h : closure (L j).refs ≤ K.piece i) :
    (L j).test ((res R (h.trans (show K.piece i ≤ U from K.subset i))).obj A) ↔
      (L j).test ((res R h).obj (D.obj i)) := by
  let p := Inclusion.Data.project (F := presheaf R) (U := K.piece) i
  let f := (res R h).mapIso (p.mapIso e)
  exact ⟨(L j).invariant f, (L j).invariant f.symm⟩

/-- The comparison functor detects simultaneous satisfaction of all Laws
when each support is contained in one patch of the cover. -/
theorem accepts_iff (joint : SupportCover.Together K (fun j => (L j).refs))
    (A : Model R U) :
    accepts L U A ↔ acceptsLocally L K ((comparison R K).obj A) := by
  constructor
  · intro a i j h
    exact a j (h.trans (show K.piece i ≤ U from K.subset i))
  · intro a j _
    obtain ⟨i, hi⟩ := joint j
    exact a i j (closure_le_iff.mpr hi)

/-- Theorem 10.3 applies to any reconstruction equipped with its
identification with the given descent object. -/
theorem accepts_iff_of_iso (joint : SupportCover.Together K (fun j => (L j).refs))
    (A : Model R U) (D : Inclusion.Data (presheaf R) K.piece)
    (e : (comparison R K).obj A ≅ D) : accepts L U A ↔ acceptsLocally L K D :=
  (accepts_iff L K joint A).trans ⟨locally_of_iso L K e, locally_of_iso L K e.symm⟩

end SHIGURE.DeclFields
