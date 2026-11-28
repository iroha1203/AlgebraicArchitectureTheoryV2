import Formal.SHIGURE.Part2.Schemes.ModuleTensor
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Topology.Sheaves.Over

/-! # Local Hom of module sheaves

## Implementation notes

The local morphisms are compatible families of linear maps on all subopens.
Their module structure uses restriction of the coefficients, and their
sheaf condition is inherited from the sheaf of local additive morphisms.
The over category makes restrictions literal precomposition. A construction
using only morphisms of global-section modules would lose these local data
on a general scheme. The tensor-Hom equivalence uses the sectionwise tensor
product and its sheafification universal property.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

variable {X : Scheme.{u}}

/-- Scalar multiplication on a module section, with its open explicit. -/
private abbrev sectionSmul (N : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (m : Γ(N, U)) : Γ(N, U) := r • m

/-- Linear maps on a smaller open, viewed over the original section ring. -/
private abbrev localLinearFamilyObj (M N : X.Modules) (U : X.Opens)
    (V : Over U) : ModuleCat Γ(X, U) :=
  letI := Module.compHom (Γ(M, V.left) →ₗ[Γ(X, V.left)] Γ(N, V.left))
    (show Γ(X, U) →+* Γ(X, V.left) from (X.presheaf.map V.hom.op).hom)
  ModuleCat.of Γ(X, U) (Γ(M, V.left) →ₗ[Γ(X, V.left)] Γ(N, V.left))

private instance (M N : X.Modules) (U : X.Opens) (V : Over U) :
    Module Γ(X, U) (localLinearFamilyObj M N U V) :=
  (localLinearFamilyObj M N U V).isModule

/-- Restriction-compatible families of local linear maps. -/
private def localHomSubmodule (M N : X.Modules) (U : X.Opens) :
    Submodule Γ(X, U) (∀ V : Over U, localLinearFamilyObj M N U V) where
  carrier := { a | ∀ (V W : Over U) (i : W ⟶ V) (m : Γ(M, V.left)),
    N.presheaf.map i.left.op (a V m) = a W (M.presheaf.map i.left.op m) }
  zero_mem' := by intro V W i m; simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero]
  add_mem' := by
    intro a b ha hb V W i m
    change N.presheaf.map i.left.op (a V m + b V m) =
      a W (M.presheaf.map i.left.op m) + b W (M.presheaf.map i.left.op m)
    rw [map_add, ha, hb]
  smul_mem' := by
    intro r a ha V W i m
    change N.presheaf.map i.left.op (sectionSmul N V.left (X.presheaf.map V.hom.op r) (a V m)) =
      sectionSmul N W.left (X.presheaf.map W.hom.op r) (a W (M.presheaf.map i.left.op m))
    rw [N.map_smul, ha]
    congr 1
    exact (ConcreteCategory.congr_hom (X.presheaf.map_comp V.hom.op i.left.op) r).symm.trans
      (by rw [← op_comp, Over.w i]; rfl)

/-- Local linear maps with their restriction compatibility. -/
private abbrev LocalHom (M N : X.Modules) (U : X.Opens) := localHomSubmodule M N U

/-- A local linear family defines a natural map of abelian-group presheaves. -/
private def localHomToNatTrans (M N : X.Modules) (U : X.Opens)
    (a : LocalHom M N U) :
    (presheafHom M.presheaf N.presheaf).obj (Opposite.op U) where
  app V := AddCommGrpCat.ofHom (a.val V.unop).toAddMonoidHom
  naturality V W i := by
    ext m
    exact (a.property V.unop W.unop i.unop m).symm


/-- Restrict a compatible local linear family to a smaller open. -/
private def localHomRestrict (M N : X.Modules) {U V : X.Opens} (i : V ⟶ U)
    (a : LocalHom M N U) : LocalHom M N V :=
  ⟨fun W => a.val ((Over.map i).obj W), by
    intro W Z j m
    exact a.property _ _ ((Over.map i).map j) m⟩

/-- The module presheaf of restriction-compatible local linear maps. -/
private def localHomPresheaf (M N : X.Modules) : X.PresheafOfModules where
  obj U := ModuleCat.of _ (LocalHom M N U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
      (ModuleCat.of _ (LocalHom M N V.unop)))
    { toFun := localHomRestrict M N i.unop
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r a
        apply Subtype.ext
        funext W
        ext m
        change sectionSmul N W.left (X.presheaf.map (W.hom ≫ i.unop).op r) (a.val ((Over.map i.unop).obj W) m) =
          sectionSmul N W.left (X.presheaf.map W.hom.op (X.presheaf.map i r)) (a.val ((Over.map i.unop).obj W) m)
        rw [op_comp, Functor.map_comp]
        rfl }
  map_id U := by ext a; rfl
  map_comp i j := by ext a; rfl

/-- Evaluate a local natural transformation on a smaller open. -/
private def localNatApp (M N : X.Modules) (U : X.Opens)
    (a : (presheafHom M.presheaf N.presheaf).obj (Opposite.op U))
    (V : Over U) : Γ(M, V.left) →+ Γ(N, V.left) :=
  (a.app (Opposite.op V)).hom

/-- The linear natural transformations form a subfunctor of internal Hom. -/
private def localHomSubfunctor (M N : X.Modules) :
    Subfunctor (presheafHom M.presheaf N.presheaf) where
  obj U := { a | ∀ (V : Over U.unop) (r : Γ(X, V.left)) (m : Γ(M, V.left)),
    localNatApp M N U.unop a V (r • m) = r • localNatApp M N U.unop a V m }
  map := by
    intro U V i a ha W r m
    exact ha ((Over.map i.unop).obj W) r m

/-- Identify the two descriptions of local linear maps. -/
private def localHomTypesIso (M N : X.Modules) :
    (localHomPresheaf M N).presheaf ⋙ forget AddCommGrpCat ≅
      (localHomSubfunctor M N).toFunctor :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun a => ⟨localHomToNatTrans M N U.unop a,
        fun V r m => (a.val V).map_smul r m⟩
      invFun := fun a =>
        ⟨fun V =>
          { toFun := a.val.app (Opposite.op V)
            map_add' := map_add _
            map_smul' := a.property V }, by
          intro V W i m
          exact (ConcreteCategory.congr_hom (a.val.naturality i.op) m).symm⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl })
    (by intro U V i; rfl)

/-- Local scalar-linearity descends through sheaf separation. -/
private theorem localHomSubfunctor_isSheaf (M N : X.Modules) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (localHomSubfunctor M N).toFunctor := by
  let J := Opens.grothendieckTopology X
  have hHom := (N.isSheaf.hom M.presheaf)
  rw [isSheaf_iff_isSheaf_of_type] at hHom ⊢
  apply (Subfunctor.isSheaf_iff _ hHom).2
  intro U a ha V r m
  have hN := (Presheaf.isSheaf_comp_of_isSheaf J N.presheaf (forget AddCommGrpCat) N.isSheaf)
  rw [isSheaf_iff_isSheaf_of_type] at hN
  apply (hN _ (J.pullback_stable V.hom ha)).isSeparatedFor.ext
  intro W i hi
  change N.presheaf.map i.op (a.app (Opposite.op V) (r • m)) =
    N.presheaf.map i.op (sectionSmul N V.left r (localNatApp M N _ a V m))
  let j : Over.mk (i ≫ V.hom) ⟶ V := Over.homMk i
  have h (x : Γ(M, V.left)) :
      localNatApp M N _ a (Over.mk (i ≫ V.hom)) (M.presheaf.map i.op x) =
        N.presheaf.map i.op (localNatApp M N _ a V x) :=
    ConcreteCategory.congr_hom (a.naturality j.op) x
  change N.presheaf.map i.op (localNatApp M N _ a V (r • m)) =
    N.presheaf.map i.op (sectionSmul N V.left r (localNatApp M N _ a V m))
  dsimp only [sectionSmul]
  rw [← h, N.map_smul, M.map_smul, ← h]
  exact hi (Over.mk (𝟙 W)) (X.presheaf.map i.op r) (M.presheaf.map i.op m)

/-- The module sheaf of local linear morphisms, with restricted coefficient action. -/
def moduleHom (M N : X.Modules) : X.Modules where
  val := localHomPresheaf M N
  isSheaf := by
    apply Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X)
      (localHomPresheaf M N).presheaf (forget AddCommGrpCat)
    exact (Presheaf.isSheaf_of_iso_iff (localHomTypesIso M N)).2
      (localHomSubfunctor_isSheaf M N)

/-- Evaluation of a local morphism on the open itself. -/
def moduleHomEval (M N : X.Modules) (U : X.Opens) :
    Γ(moduleHom M N, U) →ₗ[Γ(X, U)] (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) where
  toFun a := (show LocalHom M N U from a).val (Over.mk (𝟙 U))
  map_add' := fun _ _ => rfl
  map_smul' := by
    intro r a
    ext m
    change sectionSmul N U (X.presheaf.map (𝟙 U).op r) _ = sectionSmul N U r _
    rw [op_id, X.presheaf.map_id]
    rfl

/-- Curry a tensor map into a compatible family of local linear maps. -/
private def curryLocal (M N P : X.Modules)
    (g : tensorPresheaf P M ⟶ N.val) (U : X.Opens) (p : Γ(P, U)) :
    LocalHom M N U :=
  ⟨fun V =>
    { toFun := fun m => g.app (Opposite.op V.left)
        ((P.val.map V.hom.op p : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m)
      map_add' := by
        intro m n
        rw [TensorProduct.tmul_add, map_add]
      map_smul' := by
        intro r m
        rw [TensorProduct.tmul_smul]
        exact (g.app _).hom.map_smul r _ }, by
    intro V W i m
    change N.val.map i.left.op (g.app _ (_ ⊗ₜ[Γ(X, V.left)] m)) = _
    rw [← PresheafOfModules.naturality_apply g i.left.op]
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
    apply congrArg (fun p' : Γ(P, W.left) =>
      g.app (Opposite.op W.left) (p' ⊗ₜ[Γ(X, W.left)] M.presheaf.map i.left.op m))
    exact (P.val.map_comp_apply V.hom.op i.left.op p).symm.trans
      (by rw [← op_comp, Over.w i]; rfl)⟩

/-- Curry a tensor-presheaf morphism into the local Hom sheaf. -/
private def curryMap (M N P : X.Modules) (g : tensorPresheaf P M ⟶ N.val) :
    P.val ⟶ (moduleHom M N).val where
  app U := ModuleCat.ofHom
    { toFun := curryLocal M N P g U.unop
      map_add' := by
        intro p q
        apply Subtype.ext
        funext V
        ext m
        change g.app (Opposite.op V.left)
            ((P.val.map V.hom.op (p + q) : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m) =
          g.app (Opposite.op V.left)
            ((P.val.map V.hom.op p : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m) +
          g.app (Opposite.op V.left)
            ((P.val.map V.hom.op q : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m)
        rw [map_add, TensorProduct.add_tmul, map_add]
      map_smul' := by
        intro r p
        apply Subtype.ext
        funext V
        ext m
        let rV : Γ(X, V.left) := X.presheaf.map V.hom.op r
        have hp : (P.val.map V.hom.op (r • p) : Γ(P, V.left)) =
            sectionSmul P V.left rV (P.val.map V.hom.op p) :=
          P.val.map_smul V.hom.op r p
        change g.app (Opposite.op V.left)
            ((P.val.map V.hom.op (r • p) : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m) =
          sectionSmul N V.left rV
            (g.app (Opposite.op V.left)
              ((P.val.map V.hom.op p : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m))
        rw [hp]
        dsimp only [sectionSmul]
        rw [← TensorProduct.smul_tmul']
        exact (g.app _).hom.map_smul rV _ }
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext W
    ext m
    change g.app (Opposite.op W.left)
        ((P.val.map W.hom.op (P.val.map i p) : Γ(P, W.left)) ⊗ₜ[Γ(X, W.left)] m) =
      g.app (Opposite.op W.left)
        ((P.val.map (W.hom ≫ i.unop).op p : Γ(P, W.left)) ⊗ₜ[Γ(X, W.left)] m)
    apply congrArg (fun p' : Γ(P, W.left) =>
      g.app (Opposite.op W.left) (p' ⊗ₜ[Γ(X, W.left)] m))
    exact (P.val.map_comp_apply i W.hom.op p).symm

/-- Evaluate a local Hom-valued morphism on pure tensors. -/
private def uncurryMap (M N P : X.Modules) (b : P.val ⟶ (moduleHom M N).val) :
    tensorPresheaf P M ⟶ N.val where
  app U := ModuleCat.ofHom (TensorProduct.lift
    ((moduleHomEval M N U.unop).comp
      (show Γ(P, U.unop) →ₗ[Γ(X, U.unop)] Γ(moduleHom M N, U.unop) from
        (b.app U).hom)))
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p m
    change moduleHomEval M N V.unop (b.app V (P.val.map i p)) (M.val.map i m) =
      N.val.map i (moduleHomEval M N U.unop (b.app U p) m)
    rw [PresheafOfModules.naturality_apply b i]
    exact ((show LocalHom M N U.unop from b.app U p).property
      (Over.mk (𝟙 U.unop)) (Over.mk i.unop) (Over.homMk i.unop) m).symm

/-- Tensor-Hom adjunction before sheafification, evaluated on all local sections. -/
def moduleHomPresheafHomEquiv (M N P : X.Modules) :
    (tensorPresheaf P M ⟶ N.val) ≃ (P.val ⟶ (moduleHom M N).val) where
  toFun := curryMap M N P
  invFun := uncurryMap M N P
  left_inv g := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p m
    change g.app U ((P.val.map (𝟙 U.unop).op p : Γ(P, U.unop)) ⊗ₜ m) = g.app U (p ⊗ₜ m)
    rw [op_id, P.val.map_id]
    rfl
  right_inv b := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext V
    ext m
    change moduleHomEval M N V.left
      (b.app (Opposite.op V.left) (P.val.map V.hom.op p)) m = _
    exact congrArg (fun a : Γ(moduleHom M N, V.left) => moduleHomEval M N V.left a m)
      (PresheafOfModules.naturality_apply b V.hom.op p)

/-- Currying commutes with precomposition in the external tensor factor. -/
private theorem curryMap_precomp (M N P Q : X.Modules) (f : Q.val ⟶ P.val)
    (g : tensorPresheaf P M ⟶ N.val) :
    curryMap M N Q (PresheafOfModules.Monoidal.tensorHom f (𝟙 M.val) ≫ g) =
      f ≫ curryMap M N P g := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  funext V
  ext m
  change g.app (Opposite.op V.left)
      ((f.app (Opposite.op V.left) (Q.val.map V.hom.op q) : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m) =
    g.app (Opposite.op V.left)
      ((P.val.map V.hom.op (f.app U q) : Γ(P, V.left)) ⊗ₜ[Γ(X, V.left)] m)
  exact congrArg (fun p' : Γ(P, V.left) =>
    g.app (Opposite.op V.left) (p' ⊗ₜ[Γ(X, V.left)] m))
      (PresheafOfModules.naturality_apply f V.hom.op q)

/-- Tensor-Hom adjunction for actual module sheaves, obtained by module sheafification. -/
def moduleHomHomEquiv (M N P : X.Modules) :
    (tensorModule P M ⟶ N) ≃ (P ⟶ moduleHom M N) :=
  (tensorModuleHomEquiv P M N).trans
    ((moduleHomPresheafHomEquiv M N P).trans
      { toFun := fun f => ⟨f⟩
        invFun := fun f => f.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

/-- The local tensor-Hom representation is natural in its test module. -/
theorem moduleHomHomEquiv_precomp (M N P Q : X.Modules) (f : Q ⟶ P)
    (g : tensorModule P M ⟶ N) :
    moduleHomHomEquiv M N Q (tensorModuleMap f (𝟙 M) ≫ g) =
      f ≫ moduleHomHomEquiv M N P g := by
  apply SheafOfModules.hom_ext
  change curryMap M N Q
      (tensorModuleHomEquiv Q M N (tensorModuleMap f (𝟙 M) ≫ g)) =
    f.val ≫ curryMap M N P (tensorModuleHomEquiv P M N g)
  have h := (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).homEquiv_naturality_left
      (PresheafOfModules.Monoidal.tensorHom f.val (𝟙 M.val)) g
  change tensorModuleHomEquiv Q M N (tensorModuleMap f (𝟙 M) ≫ g) =
    PresheafOfModules.Monoidal.tensorHom f.val (𝟙 M.val) ≫
      tensorModuleHomEquiv P M N g at h
  rw [h, curryMap_precomp]

/-- Precompose a local linear family with a module-sheaf morphism. -/
private def localHomPrecomp {M N : X.Modules} (f : M ⟶ N) (P : X.Modules)
    (U : X.Opens) (a : LocalHom N P U) : LocalHom M P U :=
  ⟨fun V => (a.val V).comp (f.val.app (Opposite.op V.left)).hom, by
    intro V W i m
    change P.presheaf.map i.left.op (a.val V (f.app V.left m)) =
      a.val W (f.app W.left (M.presheaf.map i.left.op m))
    rw [a.property V W i]
    exact congrArg (a.val W)
      (PresheafOfModules.naturality_apply f.val i.left.op m).symm⟩

/-- Precomposition of local linear morphisms by an actual module-sheaf map. -/
def moduleHomPrecomp {M N : X.Modules} (f : M ⟶ N) (P : X.Modules) :
    moduleHom N P ⟶ moduleHom M P where
  val :=
    { app U := ModuleCat.ofHom
        { toFun := localHomPrecomp f P U.unop
          map_add' := by intro a b; rfl
          map_smul' := by intro r a; rfl }
      naturality {U V} i := by ext a; rfl }

/-- Currying commutes with precomposition in the internal Hom argument. -/
private theorem curryMap_map_left (M N P Q : X.Modules) (f : M ⟶ N)
    (g : tensorPresheaf Q N ⟶ P.val) :
    curryMap M P Q (PresheafOfModules.Monoidal.tensorHom (𝟙 Q.val) f.val ≫ g) =
      curryMap N P Q g ≫ (moduleHomPrecomp f P).val := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  funext V
  ext m
  rfl

/-- Tensor-Hom representation intertwines precomposition in its internal argument. -/
theorem moduleHomHomEquiv_map_left (M N P Q : X.Modules) (f : M ⟶ N)
    (g : tensorModule Q N ⟶ P) :
    moduleHomHomEquiv M P Q (tensorModuleMap (𝟙 Q) f ≫ g) =
      moduleHomHomEquiv N P Q g ≫ moduleHomPrecomp f P := by
  apply SheafOfModules.hom_ext
  change curryMap M P Q
      (tensorModuleHomEquiv Q M P (tensorModuleMap (𝟙 Q) f ≫ g)) =
    curryMap N P Q (tensorModuleHomEquiv Q N P g) ≫ (moduleHomPrecomp f P).val
  have h := (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).homEquiv_naturality_left
      (PresheafOfModules.Monoidal.tensorHom (𝟙 Q.val) f.val) g
  change tensorModuleHomEquiv Q M P (tensorModuleMap (𝟙 Q) f ≫ g) =
    PresheafOfModules.Monoidal.tensorHom (𝟙 Q.val) f.val ≫
      tensorModuleHomEquiv Q N P g at h
  rw [h, curryMap_map_left]

/-- A local compatible family gives the actual morphism on the open subscheme. -/
private def localHomToRestriction (M N : X.Modules) (U : X.Opens)
    (a : LocalHom M N U) : M.restrict U.ι ⟶ N.restrict U.ι where
  val :=
    { app W := ModuleCat.ofHom
        (X := (M.restrict U.ι).val.obj W) (Y := (N.restrict U.ι).val.obj W)
        { toFun := fun m => a.val (Over.mk (homOfLE (U.ι_image_le W.unop))) m
          map_add' := fun _ _ => map_add _ _ _
          map_smul' := by
            intro r m
            change a.val (Over.mk (homOfLE (U.ι_image_le W.unop)))
                (sectionSmul M _ ((U.ι.appIso W.unop).inv r) m) =
              sectionSmul N _ ((U.ι.appIso W.unop).inv r)
                (a.val (Over.mk (homOfLE (U.ι_image_le W.unop))) m)
            exact (a.val (Over.mk (homOfLE (U.ι_image_le W.unop)))).map_smul _ _ }
      naturality {W Z} i := by
        ext m
        change a.val (Over.mk (homOfLE (U.ι_image_le Z.unop)))
            (M.presheaf.map (U.ι.opensFunctor.map i.unop).op m) =
          N.presheaf.map (U.ι.opensFunctor.map i.unop).op
            (a.val (Over.mk (homOfLE (U.ι_image_le W.unop))) m)
        exact (a.property (Over.mk (homOfLE (U.ι_image_le W.unop)))
          (Over.mk (homOfLE (U.ι_image_le Z.unop)))
          (Over.homMk (U.ι.opensFunctor.map i.unop)) m).symm }

/-- A restricted morphism is linear over the original section ring on each image open. -/
private def restrictedHomImageMap (M N : X.Modules) (U : X.Opens)
    (h : M.restrict U.ι ⟶ N.restrict U.ι) (W : U.toScheme.Opens) :
    Γ(M, U.ι ''ᵁ W) →ₗ[Γ(X, U.ι ''ᵁ W)] Γ(N, U.ι ''ᵁ W) where
  toFun := h.app W
  map_add' := map_add _
  map_smul' := by
    intro r m
    have hm := (h.val.app (Opposite.op W)).hom.map_smul ((U.ι.appIso W).hom r) m
    change h.app W (sectionSmul M _ ((U.ι.appIso W).inv ((U.ι.appIso W).hom r)) m) =
      sectionSmul N _ ((U.ι.appIso W).inv ((U.ι.appIso W).hom r)) (h.app W m) at hm
    simpa only [CommRingCat.inv_hom_apply] using hm

/-- Transporting a local linear map along an equality of opens preserves its coefficients. -/
private def transportLocalLinearMap (M N : X.Modules) {V W : X.Opens} (e : W = V)
    (h : Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)) : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V) := by
  subst V
  exact h

/-- The preimage of a subopen has that subopen as image in the ambient scheme. -/
private theorem restrictionPreimageImage (U : X.Opens) (V : Over U) :
    U.ι ''ᵁ (U.ι ⁻¹ᵁ V.left) = V.left := by
  rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr (leOfHom V.hom)

/-- Transport of a local linear map is conjugation by the actual restriction isomorphisms. -/
private theorem transportLocalLinearMap_apply (M N : X.Modules) {V W : X.Opens} (e : W = V)
    (h : Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)) (m : Γ(M, V)) :
    transportLocalLinearMap M N e h m =
      N.presheaf.map (eqToHom e.symm).op (h (M.presheaf.map (eqToHom e).op m)) := by
  subst V
  simp only [eqToHom_refl, op_id]
  rw [M.presheaf.map_id, N.presheaf.map_id]
  rfl

/-- A morphism on an open subscheme supplies its compatible maps on every ambient subopen. -/
private def localHomFromRestriction (M N : X.Modules) (U : X.Opens)
    (h : M.restrict U.ι ⟶ N.restrict U.ι) : LocalHom M N U := by
  refine ⟨fun V => transportLocalLinearMap M N (restrictionPreimageImage U V)
    (restrictedHomImageMap M N U h (U.ι ⁻¹ᵁ V.left)), ?_⟩
  intro V W i m
  rw [transportLocalLinearMap_apply, transportLocalLinearMap_apply]
  let j := (Opens.map U.ι.base).map i.left
  have hh := PresheafOfModules.naturality_apply h.val j.op
    (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m)
  change h.app (U.ι ⁻¹ᵁ W.left)
      (M.presheaf.map (U.ι.opensFunctor.map j).op
        (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m)) =
    N.presheaf.map (U.ι.opensFunctor.map j).op
      (h.app (U.ι ⁻¹ᵁ V.left)
        (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m)) at hh
  have hh' := congrArg (N.presheaf.map (eqToHom (restrictionPreimageImage U W).symm).op) hh
  change N.presheaf.map i.left.op
      (N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op
        (h.app (U.ι ⁻¹ᵁ V.left) (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m))) =
    N.presheaf.map (eqToHom (restrictionPreimageImage U W).symm).op
      (h.app (U.ι ⁻¹ᵁ W.left)
        (M.presheaf.map (eqToHom (restrictionPreimageImage U W)).op (M.presheaf.map i.left.op m)))
  have hm : M.presheaf.map (U.ι.opensFunctor.map j).op
      (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m) =
      M.presheaf.map (eqToHom (restrictionPreimageImage U W)).op (M.presheaf.map i.left.op m) := by
    change (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op ≫
        M.presheaf.map (U.ι.opensFunctor.map j).op) m =
      (M.presheaf.map i.left.op ≫ M.presheaf.map (eqToHom (restrictionPreimageImage U W)).op) m
    rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]
    exact congrArg (fun k => M.presheaf.map k m) (Subsingleton.elim _ _)
  have hn : N.presheaf.map i.left.op
      (N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op
        (h.app (U.ι ⁻¹ᵁ V.left) (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m))) =
      N.presheaf.map (eqToHom (restrictionPreimageImage U W).symm).op
        (N.presheaf.map (U.ι.opensFunctor.map j).op
          (h.app (U.ι ⁻¹ᵁ V.left) (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m))) := by
    change (N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op ≫
        N.presheaf.map i.left.op) _ =
      (N.presheaf.map (U.ι.opensFunctor.map j).op ≫
        N.presheaf.map (eqToHom (restrictionPreimageImage U W).symm).op) _
    rw [← N.presheaf.map_comp, ← N.presheaf.map_comp]
    exact congrArg (fun k => N.presheaf.map k _) (Subsingleton.elim _ _)
  exact hn.trans (hh'.symm.trans (congrArg (fun z =>
    N.presheaf.map (eqToHom (restrictionPreimageImage U W).symm).op
      (h.app (U.ι ⁻¹ᵁ W.left) z)) hm))

/-- Evaluation is compatible with restricting the section and its argument. -/
theorem moduleHomEval_restrict (M N : X.Modules) {U V : X.Opens} (i : V ⟶ U)
    (a : Γ(moduleHom M N, U)) (m : Γ(M, U)) :
    moduleHomEval M N V ((moduleHom M N).presheaf.map i.op a)
        (M.presheaf.map i.op m) = N.presheaf.map i.op (moduleHomEval M N U a m) := by
  exact ((show LocalHom M N U from a).property
    (Over.mk (𝟙 U)) (Over.mk i) (Over.homMk i) m).symm

/-- The sheaf Hom's sections are actual morphisms of the restricted module sheaves. -/
def moduleHomSectionsEquiv (M N : X.Modules) (U : X.Opens) :
    Γ(moduleHom M N, U) ≃ (M.restrict U.ι ⟶ N.restrict U.ι) where
  toFun := localHomToRestriction M N U
  invFun := localHomFromRestriction M N U
  left_inv a := by
    apply Subtype.ext
    funext V
    ext m
    change transportLocalLinearMap M N (restrictionPreimageImage U V)
      (restrictedHomImageMap M N U (localHomToRestriction M N U a) (U.ι ⁻¹ᵁ V.left)) m = a.val V m
    rw [transportLocalLinearMap_apply]
    let W := U.ι ⁻¹ᵁ V.left
    let Z : Over U := Over.mk (homOfLE (U.ι_image_le W))
    let j : Z ⟶ V := Over.homMk (eqToHom (restrictionPreimageImage U V))
    change N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op
      (a.val Z (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m)) = a.val V m
    have hh := a.property V Z j m
    change N.presheaf.map (eqToHom (restrictionPreimageImage U V)).op (a.val V m) =
      a.val Z (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m) at hh
    calc
      _ = N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op
          (N.presheaf.map (eqToHom (restrictionPreimageImage U V)).op (a.val V m)) :=
        congrArg (N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op) hh.symm
      _ = a.val V m := ?_
    change (N.presheaf.map (eqToHom (restrictionPreimageImage U V)).op ≫
      N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op) (a.val V m) = _
    rw [← N.presheaf.map_comp]
    have hi : (eqToHom (restrictionPreimageImage U V)).op ≫
        (eqToHom (restrictionPreimageImage U V).symm).op = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [hi, N.presheaf.map_id]
    rfl
  right_inv h := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    ext m
    let V : Over U := Over.mk (homOfLE (U.ι_image_le W.unop))
    change transportLocalLinearMap M N (restrictionPreimageImage U V)
      (restrictedHomImageMap M N U h (U.ι ⁻¹ᵁ V.left)) m = h.val.app W m
    rw [transportLocalLinearMap_apply]
    let j : U.ι ⁻¹ᵁ V.left ⟶ W.unop := eqToHom (U.ι.preimage_image_eq W.unop)
    have hj : U.ι.opensFunctor.map j = eqToHom (restrictionPreimageImage U V) :=
      Subsingleton.elim _ _
    have hh := PresheafOfModules.naturality_apply h.val j.op m
    change h.app (U.ι ⁻¹ᵁ V.left) (M.presheaf.map (U.ι.opensFunctor.map j).op m) =
      N.presheaf.map (U.ι.opensFunctor.map j).op (h.val.app W m) at hh
    change N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op
      (h.app (U.ι ⁻¹ᵁ V.left) (M.presheaf.map (eqToHom (restrictionPreimageImage U V)).op m)) =
      h.val.app W m
    rw [hj] at hh
    calc
      _ = N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op
          (N.presheaf.map (eqToHom (restrictionPreimageImage U V)).op (h.val.app W m)) :=
        congrArg (N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op) hh
      _ = h.val.app W m := ?_
    change (N.presheaf.map (eqToHom (restrictionPreimageImage U V)).op ≫
      N.presheaf.map (eqToHom (restrictionPreimageImage U V).symm).op) (h.val.app W m) = _
    rw [← N.presheaf.map_comp]
    have hi : (eqToHom (restrictionPreimageImage U V)).op ≫
        (eqToHom (restrictionPreimageImage U V).symm).op = 𝟙 _ := Subsingleton.elim _ _
    rw [hi, N.presheaf.map_id]
    rfl

/-- The local-morphism comparison evaluates on an open by the corresponding compatible family map. -/
theorem moduleHomSectionsEquiv_app (M N : X.Modules) (U : X.Opens)
    (a : Γ(moduleHom M N, U)) (W : U.toScheme.Opens) (m : Γ(M.restrict U.ι, W)) :
    (moduleHomSectionsEquiv M N U a).app W m =
      moduleHomEval M N (U.ι ''ᵁ W)
        ((moduleHom M N).presheaf.map (homOfLE (U.ι_image_le W)).op a) m := rfl

/-- On the whole open subscheme, the section comparison is evaluation on the original open. -/
theorem moduleHomSectionsEquiv_app_top (M N : X.Modules) (U : X.Opens)
    (a : Γ(moduleHom M N, U)) (m : Γ(M, U)) :
    (moduleHomSectionsEquiv M N U a).app ⊤
        (M.presheaf.map (eqToHom U.ι_image_top).op m) =
      N.presheaf.map (eqToHom U.ι_image_top).op (moduleHomEval M N U a m) := by
  let Z : Over U := Over.mk (homOfLE (U.ι_image_le ⊤))
  let j : Z ⟶ Over.mk (𝟙 U) := Over.homMk (eqToHom U.ι_image_top)
  exact ((show LocalHom M N U from a).property (Over.mk (𝟙 U)) Z j m).symm

/-- Precomposition of local families is precomposition of the actual restricted morphisms. -/
theorem moduleHomEval_precomp {M N : X.Modules} (f : M ⟶ N)
    (P : X.Modules) (U : X.Opens) (a : Γ(moduleHom N P, U)) :
    moduleHomEval M P U ((moduleHomPrecomp f P).app U a) =
      (moduleHomEval N P U a).comp ((f.val.app (Opposite.op U)).hom) := by
  ext m
  rfl

/-- Precomposition of local families is precomposition of the actual restricted morphisms. -/
theorem moduleHomSectionsEquiv_precomp {M N : X.Modules} (f : M ⟶ N)
    (P : X.Modules) (U : X.Opens) (a : Γ(moduleHom N P, U)) :
    moduleHomSectionsEquiv M P U ((moduleHomPrecomp f P).app U a) =
      (Scheme.Modules.restrictFunctor U.ι).map f ≫ moduleHomSectionsEquiv N P U a := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  ext m
  rfl

end

end SHIGURE.SchemeDescent
