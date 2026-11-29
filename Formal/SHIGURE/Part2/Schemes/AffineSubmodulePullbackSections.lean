import Formal.SHIGURE.Part2.Schemes.AffinePullbackSections

/-! # Naturality of actual affine pullback sections

The ordinary pullback adjunction and sheaf restrictions determine the
coefficient naturality equation; no chosen source comparison is an input.
-/

namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
noncomputable section
universe u

/-- Pullback on actual affine sections commutes with every source module map. -/
theorem affinePullbackSectionsMap_naturality {X Y : Scheme.{u}}
    (f : Y ⟶ X) {M N : X.Modules} (q : M ⟶ N)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    ((pullback f).map q).val.app (op V.1) (affinePullbackSectionsMap f M U V inside x) =
      affinePullbackSectionsMap f N U V inside (q.val.app (op U.1) x) := by
  rw [affinePullbackSectionsMap_apply, affinePullbackSectionsMap_apply]
  have h := congrArg (fun m => m.val.app (op U.1) x)
    ((pullbackPushforwardAdjunction f).unit.naturality q)
  have n := congrArg (fun m => m
    (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) x))
    (((pullback f).map q).val.naturality (homOfLE inside).op)
  change _ = _ at h
  change _ = _ at n
  exact n.trans (congrArg (((pullback f).obj N).presheaf.map (homOfLE inside).op) h.symm)

end
end SHIGURE.SchemeDescent

