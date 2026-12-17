import Formal.SHIGURE.Part4.DeformationsObstructions.SiteSubgroup

/-! # The connecting homomorphism after Theorem 12.13

## Implementation notes

The sum of two local families lifts the sum of their sections. We keep
this operation indexed by both sections since a single fiber of the
projection need not be closed under addition. Formula (12.7) computes
the sum on each ordered product. Choice independence then allows the
homomorphism to have domain the subgroup of sections in Section 12.7.
-/

noncomputable section
namespace SHIGURE.SiteCech.Kernel
open CategoryTheory Opposite
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} {U : I → Over W}
  (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}} {ι : M ⟶ E} {π : E ⟶ Q}
  (k : Kernel ι π) {s r : Q.obj (op W)}

/-- The local lifts used for the sum in the paragraph following Theorem 12.13. -/
def addChoices (x : Choices U π s) (y : Choices U π r) : Choices U π (s + r) :=
  ⟨x.val + y.val,by rw [map_add,x.property,y.property,map_add]⟩

/-- Injectivity in (12.6) detects the sum in (12.7) on every ordered pair. -/
theorem gap_add (x : Choices U π s) (y : Choices U π r) :
    k.gap N (addChoices x y) = k.gap N x + k.gap N y := by
  funext p
  rw [Pi.add_apply]
  apply k.mono (N.obj p).left
  rw [map_add,k.pair_value,k.pair_value,k.pair_value]
  simp only [addChoices,Pi.add_apply,map_add,add_sub_add_comm]

/-- Any witnesses of local liftability give the same addition law on the
specified classes by the choice independence of Theorem 12.13. -/
theorem specified_add (hs : Nonempty (Choices U π s)) (hr : Nonempty (Choices U π r))
    (hsr : Nonempty (Choices U π (s + r))) :
    k.specified N hsr = k.specified N hs + k.specified N hr := by
  let x := Classical.choice hs
  let y := Classical.choice hr
  rw [k.specified_eq N hsr (addChoices x y),k.specified_eq N hs x,k.specified_eq N hr y,
    ← map_add]
  exact congrArg (classOf N M 1) (Subtype.ext (k.gap_add N x y))

/-- The homomorphism of Section 12.7 on all sections lifting over the given cover. -/
def connecting : liftable U π →+ H N M 1 :=
  AddMonoidHom.mk' (fun a : liftable U π => k.specified N (s := a.val) a.property)
    fun a b => k.specified_add N (s := a.val) (r := b.val) a.property b.property (a+b).property

/-- Evaluation of the connecting homomorphism recovers the specified class. -/
theorem connecting_apply (a : liftable U π) :
    k.connecting N a = k.specified N (s := a.val) a.property := rfl

/-- Every family of lifts in Theorem 12.13 computes the homomorphism through
the cocycle of (12.7), including the components with repeated indices. -/
theorem connecting_eq (a : liftable U π) (x : Choices U π a.val) :
    k.connecting N a = classOf N M 1 (k.cocycle N x) :=
  k.specified_eq N a.property x

end SHIGURE.SiteCech.Kernel
