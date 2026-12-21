import Formal.SHIGURE.Part3.SemanticChanges.NativeSetContextRowTransportCoherence
import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly

/-! # Transporting a row of model categories and its total category (§22.2)

## Implementation notes

A row has one category for each theory, with pullback along interpretations.
The row isomorphism retains both directions of reconstruction. The strict
transport of Part III then supplies the action on the whole category, including
the equality transport in each fiber. Applying a comparison just to the objects
would lose the square for a change of theory. The coefficient square below uses
the original coefficient changes of Setting 7.1 and the same naturality cell.
-/

noncomputable section

universe u v j h b k

namespace SHIGURE.Reconstruction.Rows

open CategoryTheory Opposite SemanticChanges SemanticChanges.StrictSetRowTransport

variable {J : Type j} [Category.{h} J]
variable {F G H K : Jᵒᵖ ⥤ Cat.{v,u}}

/-- An isomorphism on rows gives inverse functors on *all* total arrows. -/
def totalIso (e : F ≅ G) :
    Cat.of (TotalCategory F.toPseudoFunctor') ≅ Cat.of (TotalCategory G.toPseudoFunctor') where
  hom := (total e.hom).toCatHom
  inv := (total e.inv).toCatHom
  hom_inv_id := by
    apply Cat.ext
    change total e.hom ⋙ total e.inv = 𝟭 _
    rw [← total_comp, e.hom_inv_id, total_id]
  inv_hom_id := by
    apply Cat.ext
    change total e.inv ⋙ total e.hom = 𝟭 _
    rw [← total_comp, e.inv_hom_id, total_id]

/-- Keeping the theory component commutes strictly with reading the total category. -/
theorem projection (e : F ≅ G) :
    (totalIso e).hom.toFunctor ⋙ Pseudofunctor.CoGrothendieck.forget G.toPseudoFunctor' =
      Pseudofunctor.CoGrothendieck.forget F.toPseudoFunctor' := rfl

/-- The local action of a change of coefficients or restriction of contexts. -/
def transport (e : F ≅ G) (d : H ≅ K) (b : F ⟶ H) : G ⟶ K :=
  e.inv ≫ b ≫ d.hom

/-- The action is forced if it is to commute with the two readings. -/
theorem transport_iff (e : F ≅ G) (d : H ≅ K) (b : F ⟶ H) (a : G ⟶ K) :
    a = transport e d b ↔ e.hom ≫ a = b ≫ d.hom := by
  rw [transport, Iso.eq_inv_comp]

/-- The unit comparison is inherited without an extra choice of isomorphism. -/
theorem transport_id (e : F ≅ G) : transport e e (𝟙 F) = 𝟙 G := by
  rw [transport, Category.id_comp, e.inv_hom_id]

/-- Cutting a composite into two changes gives the same action. -/
theorem transport_comp {P Q : Jᵒᵖ ⥤ Cat.{v,u}} (e : F ≅ G) (d : H ≅ K) (a : P ≅ Q)
    (b : F ⟶ H) (c : H ⟶ P) :
    transport e a (b ≫ c) = transport e d b ≫ transport d a c := by
  simp only [transport, Category.assoc, Iso.hom_inv_id_assoc]

/-- The whole square commutes on the total categories, including noninvertible states. -/
theorem total_square (e : F ≅ G) (d : H ≅ K) (b : F ⟶ H) :
    (totalIso e).hom.toFunctor ⋙ total (transport e d b) =
      total b ⋙ (totalIso d).hom.toFunctor := by
  change total e.hom ⋙ total (transport e d b) = total b ⋙ total d.hom
  rw [← total_comp, ← total_comp, (transport_iff e d b _).mp rfl]

variable {B : Type b} [Category.{k} B] (D : TheoryRows.{b,k,j,h,u,v} B Jᵒᵖ)
variable {R S : B}

/-- The row arrow obtained from the coefficient square of Chapter 7. -/
def coefficient (f : R ⟶ S) : D.row R ⟶ D.row S where
  app X := (D.coeff X).map f.toLoc
  naturality {_ _} g := D.square f g

/-- Promoting the coefficient arrow uses precisely the original strong transformation. -/
theorem promote_coefficient (f : R ⟶ S) :
    promote (coefficient D f) = D.change f := rfl

/-- The reading square with the actual Part III coefficient change on the total category. -/
theorem coefficient_square (f : R ⟶ S) (e : D.row R ≅ G) (d : D.row S ≅ K) :
    (totalIso e).hom.toFunctor ⋙ total (transport e d (coefficient D f)) =
      Pseudofunctor.CoGrothendieck.map (D.change f) ⋙ (totalIso d).hom.toFunctor :=
  total_square e d (coefficient D f)

end SHIGURE.Reconstruction.Rows
