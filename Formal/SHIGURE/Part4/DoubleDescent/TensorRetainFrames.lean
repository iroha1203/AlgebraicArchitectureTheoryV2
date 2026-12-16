import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainUnary

/-! # Comparing both frames of a retained relation or partial operation -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

open TensorDomains
variable (h : V ≤ U) (A : Whole S U)

/-- The relation uses the original ambient module and its ordered frame. -/
theorem keep_relation_frame (r : Rel V) :
    (relationIso ((keep h S).obj A) r).hom ≫ frame ((keep h S).obj A).obj (.inl r) =
    (relationIso A ⟨r.val,h r.property⟩).hom ≫ frame A.obj (.inl ⟨r.val,h r.property⟩) :=
  primitive_path (SheafBridge.inclusion h) A.obj (includeSort (inside r.property))
    ((SheafBridge.inclusion (inside r.property)).relInputs ⟨r.val, retained _⟩)
    ((SheafBridge.inclusion (inside (h r.property))).relInputs ⟨r.val, retained _⟩)
    (Sum.inr (Sum.inl (.inl r)))
    ((expandedNames (SheafBridge.inclusion h)).totalArity
      (DomainCover.identify (signature V) (.inl r)))
    (A.obj.obj.total (DomainCover.identify (signature U) (.inl ⟨r.val,h r.property⟩)))

/-- The frame identifies precisely the ordered input module of the partial operation. -/
theorem keep_partial_frame (p : Partial V) :
    (partialIso ((keep h S).obj A) p).hom ≫ frame ((keep h S).obj A).obj (.inr p) =
    (partialIso A ⟨p.val,h p.property⟩).hom ≫ frame A.obj (.inr ⟨p.val,h p.property⟩) :=
  primitive_path (SheafBridge.inclusion h) A.obj (includeSort (inside p.property))
    (congrArg Arity.inputs ((SheafBridge.inclusion (inside p.property)).partialArity
      ⟨p.val, retained _⟩))
    (congrArg Arity.inputs ((SheafBridge.inclusion (inside (h p.property))).partialArity
      ⟨p.val, retained _⟩))
    (Sum.inr (Sum.inl (.inr p)))
    ((expandedNames (SheafBridge.inclusion h)).totalArity
      (DomainCover.identify (signature V) (.inr p)))
    (A.obj.obj.total (DomainCover.identify (signature U) (.inr ⟨p.val,h p.property⟩)))

end SHIGURE.TensorBridge
