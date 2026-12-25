import HigherReconstruction.PaperJoins.Sec085BoothOnArrowsFromOriginalHZeroSquares
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVFoldEntryCokerNaturality31

/- The comparison of the actual constructed quartet, NOT a free Orlov
   equivalence, sends every indicated CLOSED MORPHISM to the stated
   R-linear cokernel map. Keep the ordinary iso between raw Fold and
   literal entries; do not derive arrow naturality from object labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita
open PointRecovery DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open Characteristic.Upper KoszulBounded31 SYStalk.OmegaCup31 Assemble
open TableHomLift31
set_option maxRecDepth 13000
set_option maxHeartbeats 2200000
variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I}

private def actualProjectedModuleIso85 (S : Singularity k R) {N T : Coh R}
    (e : N.M ≃ₗ[R] T.M) :
    (⟨S.coh.atModule N⟩ : Table.OriginalHZeroObj31 S.model.dg) ≅ ⟨S.coh.atModule T⟩ where
  hom := S.coh.fromMap (M:=N) (N:=T) e.toLinearMap
  inv := S.coh.fromMap (M:=T) (N:=N) e.symm.toLinearMap
  hom_inv_id := by
    change S.model.dg.comp (zero_add (0:ℤ)) _ _ = S.model.dg.ident _
    rw [← S.coh.mul, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext e.symm_apply_apply, S.coh.one]
  inv_hom_id := by
    change S.model.dg.comp (zero_add (0:ℤ)) _ _ = S.model.dg.ident _
    rw [← S.coh.mul, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext e.apply_symm_apply, S.coh.one]

private theorem actualProjectedModuleInvSquare85 (S : Singularity k R)
    {N T : Coh R} (e : N.M ≃ₗ[R] T.M) (a : N.M →ₗ[R] N.M) (b : T.M →ₗ[R] T.M)
    (h : e.toLinearMap.comp a = b.comp e.toLinearMap) :
    (show (⟨S.coh.atModule T⟩ : Table.OriginalHZeroObj31 S.model.dg) ⟶ ⟨S.coh.atModule T⟩
      from S.coh.fromMap (M:=T) (N:=T) b) ≫ (actualProjectedModuleIso85 S e).inv =
      (actualProjectedModuleIso85 S e).inv ≫ S.coh.fromMap (M:=N) (N:=N) a := by
  have hh : e.symm.toLinearMap.comp b = a.comp e.symm.toLinearMap := by
    ext x
    apply e.injective
    change e (e.symm (b x)) = e (a (e.symm x))
    rw [e.apply_symm_apply]
    have y := LinearMap.congr_fun h (e.symm x)
    simpa using y.symm
  change S.model.dg.comp (zero_add (0:ℤ))
    (S.coh.fromMap (M:=T) (N:=N) e.symm.toLinearMap)
    (S.coh.fromMap (M:=T) (N:=T) b) =
    S.model.dg.comp (zero_add (0:ℤ))
      (S.coh.fromMap (M:=N) (N:=N) a)
      (S.coh.fromMap (M:=T) (N:=N) e.symm.toLinearMap)
  rw [← S.coh.mul, ← S.coh.mul, hh]

variable (s : Fibre k R F) [IsLocalRing R]
variable (u : ConstructedProjectiveQuartetInputs31 s) (a : Affine F)

theorem actualQuartetOrlovOnRawClosedArrows85
    {J : Type} (X : Probe (P k I) (curvature F))
    (x : J → Ar X X 0) (h : ∀ j, (H X X).d 0 (x j) = 0) :
    OnArrows ((u.orlov31 a).forward a)
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule (s.cokernel X))
      ((ordinary F).includeFree.obj X)
      (fun j => (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap
        (M:=s.cokernel X) (N:=s.cokernel X) (s.foldClosedCokerMap31 (x j) (h j)))
      (push (ordinary F).includeFree X (fun j => Table.degreeZero ⟨x j, h j⟩)) := by
  let S := actualSYReferenceSingularity31 k (R:=R)
  let τ := actualConstructedProjectiveCokerSmallRoute31 s u.Q a u.drinfeld u.lifting
    u.allPerfect u.cw u.d u.cardEq u.cover u.onto
  let η : actualSYCokerDGRouteNormalization31 k s a τ :=
    actualConstructedProjectiveCokerNormalization31 s u.Q a u.drinfeld u.lifting
      u.allPerfect u.cw u.d u.cardEq u.cover u.onto
  let p : Table.OriginalHZeroObj31 (ordinary F).model.dg :=
    ⟨(ordinary F).includeFree.obj X⟩
  let f : J → (p ⟶ p) := push (ordinary F).includeFree X
    (fun j => Table.degreeZero ⟨x j, h j⟩)
  let v := actualProjectedModuleIso85 S (N:=s.cokernel X) (T:=s.entryCok (Z2.fold X)) (s.isoCok X)
  change OnArrows τ p.val (S.coh.atModule (s.cokernel X)) f _
  apply onArrowsOfActualRouteHZeroIso85 τ _ _ f _ ((η.app p).trans v.symm)
  intro j
  have hη := η.hom.naturality (f j)
  have hread : (actualSYReferenceLiteralCokerFunctor31 k s a).map (f j) =
      S.coh.fromMap (M:=s.entryCok (Z2.fold X)) (N:=s.entryCok (Z2.fold X))
        (s.onLiteralClosedCoker31 (foldEntryClosed31 (x j) (h j))) :=
    actualSYReferenceLiteralCokerFunctor_read31 k s a (foldEntryClosed31 (x j) (h j))
  have square := actualProjectedModuleInvSquare85 S (s.isoCok X)
    (s.foldClosedCokerMap31 (x j) (h j)) (s.onLiteralClosedCoker31 (foldEntryClosed31 (x j) (h j)))
    (s.foldEntryCoker_naturality31 (x j) (h j))
  change τ.originalHZeroEquiv31.functor.map (f j) ≫ (η.hom.app p ≫ v.inv) =
    (η.hom.app p ≫ v.inv) ≫ _
  calc
    _ = (τ.originalHZeroEquiv31.functor.map (f j) ≫ η.hom.app p) ≫ v.inv :=
      (Category.assoc _ _ _).symm
    _ = (η.hom.app p ≫ (actualSYReferenceLiteralCokerFunctor31 k s a).map (f j)) ≫ v.inv :=
      by rw [hη]
    _ = η.hom.app p ≫ (_ ≫ v.inv) := by rw [hread,Category.assoc]
    _ = η.hom.app p ≫ (v.inv ≫ _) := congrArg (fun g => η.hom.app p ≫ g) square
    _ = _ := (Category.assoc _ _ _).symm

#print axioms actualQuartetOrlovOnRawClosedArrows85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
