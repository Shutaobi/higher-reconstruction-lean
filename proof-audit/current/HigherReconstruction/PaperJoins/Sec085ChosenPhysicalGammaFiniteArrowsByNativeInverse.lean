import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.KNNatural
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31

/- Pull actual ordinary module maps uniquely through the chosen fully
faithful dg embedding.  No previous ExactImage, functor, Gamma
naturality, MF marking, or special equation is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory PointRecovery.Morita
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open SYStalk.OmegaCup31 DiagonalClasses
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 1750000
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable (Y : Cat.World.{0,1} k)
variable (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)
variable (inc : Table.Embedding (k:=k) Y.enhancement.dg (actualSYReferenceSingularity31 k (R:=R)).model.dg)
variable (lift : ∀ N : BRTV.Coh R, Table.Match (actualSYReferenceSingularity31 k (R:=R)).model.dg
    (inc.obj (@Γ N.M N.group N.mod N.finite)) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N))

abbrev chosenActualLiftIso85 (N : BRTV.Coh R) :
    (⟨inc.obj (Γ N.M)⟩ : Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg) ≅
      ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule N⟩ :=
  Table.originalHZeroMatchIso31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
    (A:=inc.obj (Γ N.M)) (B:=(actualSYReferenceSingularity31 k (R:=R)).coh.atModule N) (lift N)

/-- This is an additive map because native H-zero on every Hom is a
linear equivalence and both conjugating closed maps give linear pre-
and postcomposition.  The old-world map is determined, not chosen. -/
def actualChosenStalkHZeroMap85 (N T : Coh R) :
    (N.M →ₗ[R] T.M) →+ Y.enhancement.dg.Hom (Γ N.M) (Γ T.M) 0 :=
  let pre : (actualSYReferenceSingularity31 k (R:=R)).model.dg.Hom
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule T) 0 →ₗ[k]
      (actualSYReferenceSingularity31 k (R:=R)).model.dg.Hom (inc.obj (Γ N.M)) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule T) 0 :=
    onH (Table.pre (L:=(actualSYReferenceSingularity31 k (R:=R)).model.dg) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule T) (lift N).f) 0
  let post : (actualSYReferenceSingularity31 k (R:=R)).model.dg.Hom
      (inc.obj (Γ N.M)) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule T) 0 →ₗ[k]
      (actualSYReferenceSingularity31 k (R:=R)).model.dg.Hom (inc.obj (Γ N.M)) (inc.obj (Γ T.M)) 0 :=
    onH (Table.post (L:=(actualSYReferenceSingularity31 k (R:=R)).model.dg) (inc.obj (Γ N.M)) (lift T).g) 0
  ((inc.mapH (Γ N.M) (Γ T.M)).symm.toLinearMap.toAddMonoidHom).comp
    (post.toAddMonoidHom.comp (pre.toAddMonoidHom.comp ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=N) (N:=T))))

include Y Γ inc lift in
theorem actualChosenStalkHZeroMap_read85 {N T : Coh R} (f : N.M →ₗ[R] T.M) :
    inc.originalHZeroFunctor31.map (show
       (⟨Γ N.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg) ⟶ ⟨Γ T.M⟩ from
       actualChosenStalkHZeroMap85 Y Γ inc lift N T f) =
     ((chosenActualLiftIso85 Y Γ inc lift N).hom ≫ (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=N) (N:=T) f) ≫
       (chosenActualLiftIso85 Y Γ inc lift T).inv := by
  change (inc.mapH _ _) ((inc.mapH _ _).symm
    (onH (Table.post (inc.obj (Γ N.M)) (lift T).g) 0
       (onH (Table.pre ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule T) (lift N).f) 0
        ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=N) (N:=T) f)))) = _
  rw [LinearEquiv.apply_symm_apply, Table.postH, Table.preH]
  rfl

include Y Γ inc lift in
theorem actualChosenStalkHZeroMap_id85 (N : Coh R) :
    actualChosenStalkHZeroMap85 Y Γ inc lift N N (LinearMap.id : N.M →ₗ[R] N.M) =
      Y.enhancement.dg.ident (Γ N.M) := by
  apply (inc.mapH (Γ N.M) (Γ N.M)).injective
  change inc.originalHZeroFunctor31.map (show
       (⟨Γ N.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg) ⟶ ⟨Γ N.M⟩ from
       actualChosenStalkHZeroMap85 Y Γ inc lift N N (LinearMap.id : N.M →ₗ[R] N.M)) =
     inc.originalHZeroFunctor31.map (𝟙 (⟨Γ N.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg))
  rw [actualChosenStalkHZeroMap_read85, (actualSYReferenceSingularity31 k (R:=R)).coh.one,
    inc.originalHZeroFunctor31.map_id (⟨Γ N.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg)]
  change ((chosenActualLiftIso85 Y Γ inc lift N).hom ≫ 𝟙 _) ≫
    (chosenActualLiftIso85 Y Γ inc lift N).inv = 𝟙 _
  simp

include Y Γ inc lift in
theorem actualChosenStalkHZeroMap_comp85 (N T U : Coh R)
    (f : N.M →ₗ[R] T.M) (g : T.M →ₗ[R] U.M) :
    actualChosenStalkHZeroMap85 Y Γ inc lift N U (g.comp f) =
      Y.enhancement.dg.comp (zero_add (0:ℤ))
        (actualChosenStalkHZeroMap85 Y Γ inc lift T U g)
        (actualChosenStalkHZeroMap85 Y Γ inc lift N T f) := by
  let j : (⟨Γ N.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg) ⟶ ⟨Γ T.M⟩ :=
    actualChosenStalkHZeroMap85 Y Γ inc lift N T f
  let l : (⟨Γ T.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg) ⟶ ⟨Γ U.M⟩ :=
    actualChosenStalkHZeroMap85 Y Γ inc lift T U g
  apply (inc.mapH (Γ N.M) (Γ U.M)).injective
  change inc.originalHZeroFunctor31.map (show
       (⟨Γ N.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg) ⟶ ⟨Γ U.M⟩ from
       actualChosenStalkHZeroMap85 Y Γ inc lift N U (g.comp f)) =
     inc.originalHZeroFunctor31.map (j ≫ l)
  rw [Functor.map_comp, actualChosenStalkHZeroMap_read85]
  dsimp only [j, l]
  rw [actualChosenStalkHZeroMap_read85, actualChosenStalkHZeroMap_read85, (actualSYReferenceSingularity31 k (R:=R)).coh.mul]
  change (((chosenActualLiftIso85 Y Γ inc lift N).hom ≫
     ((show (⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule N⟩ : Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg) ⟶
       ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule T⟩ from (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=N) (N:=T) f) ≫
         (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=T) (N:=U) g)) ≫
    (chosenActualLiftIso85 Y Γ inc lift U).inv) = _
  simp [Category.assoc]

#print axioms actualChosenStalkHZeroMap85
#print axioms actualChosenStalkHZeroMap_read85
#print axioms actualChosenStalkHZeroMap_id85
#print axioms actualChosenStalkHZeroMap_comp85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end