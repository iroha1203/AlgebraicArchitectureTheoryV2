import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueRestricted

/-!
# Positive Laws written on closed supports in Setting 10.1

## Implementation notes

A Law on a support uses its actual selected signature and therefore cannot
mention missing sorts. Inside a larger context we translate its syntax by
the inclusion of names. Using an arbitrary invariant predicate alone would
not compare local existential witnesses on the relative Zariski site.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

/-- The complete references and a positive Law on their dependency closure. -/
structure Written (P : PrimitivePresentation.{u}) where
  /-- All names to be kept together, including any designated witnesses. -/
  refs : Set (Declaration P)
  /-- The Law in the vocabulary available on this support. -/
  statement : Law (signature (DeclarationContext.closure refs))

/-- Evaluate on the Chapter 4 structure, retaining the actual subsheaf semantics. -/
def condition (B : Scheme.{u}) (w : Written P) : Condition (rules B P) where
  refs := w.refs
  test A := (realize A).holdsLaw w.statement
  invariant e := SheafStructure.holdsLaw_of_iso ((interpretation B _).mapIso e) _

/-- Read the Law in any context containing its entire support. -/
def Written.atContext (w : Written P) (h : DeclarationContext.closure w.refs ≤ U) :
    Law (signature U) := (inclusion h).law w.statement

end SHIGURE.SheafSupport
