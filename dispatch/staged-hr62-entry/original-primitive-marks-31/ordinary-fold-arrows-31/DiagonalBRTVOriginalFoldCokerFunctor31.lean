import HigherReconstruction.DiagonalBRTVOriginalFoldCokerHZero31

/-! The canonical ordinary Fold-cokernel functor into the existing S.
The selected dg zigzag U.orlov.forward is not silently identified
with this functor: that identification is a separate normalization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (exacts)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
local notation "s" => Source.presentation A e
local notation "𝒟" => (free A.normalized.potential).dg
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def originalFoldCokerFunctor31 :
    Table.OriginalHZeroObj31 (𝒟) ⥤ Table.OriginalHZeroObj31 U.singular.model.dg where
  obj X := Fibre.originalFoldCokerObj31 U.singular s X.val
  map f := originalFoldCokerOnH031 U f
  map_id X := by
    let x : (𝒟).ZMap X.val X.val 0 := ⟨idP X.val,idP_closed X.val⟩
    refine (originalFoldCokerOnH031_cycle U nz x).trans ?_
    change U.singular.coh.fromMap (M:=s.cokernel X.val) (N:=s.cokernel X.val)
      (s.foldClosedCokerMap31 (idP X.val) (idP_closed X.val)) = _
    rw [s.foldClosedCokerMap31_id,U.singular.coh.one]
  map_comp {X Y W} f g := by
    obtain ⟨x,hx⟩ := (exacts ((𝒟).hom X.val Y.val) 0).mkQ_surjective f
    obtain ⟨y,hy⟩ := (exacts ((𝒟).hom Y.val W.val) 0).mkQ_surjective g
    change Table.degreeZero x = f at hx
    change Table.degreeZero y = g at hy
    have hp := Table.comp_cls (L:=(𝒟)) (zero_add (0:ℤ)) y x
    have hxy :
        s.foldClosedCokerMap31 (Table.zcomp (𝒟) (zero_add (0:ℤ)) y x).val
          (Table.zcomp (𝒟) (zero_add (0:ℤ)) y x).property =
            (s.foldClosedCokerMap31 y.val y.property).comp (s.foldClosedCokerMap31 x.val x.property) :=
      s.foldClosedCokerMap31_comp y.val x.val y.property x.property
    change originalFoldCokerOnH031 U ((𝒟).comp (zero_add (0:ℤ)) g f) =
      U.singular.model.dg.comp (zero_add (0:ℤ)) (originalFoldCokerOnH031 U g) (originalFoldCokerOnH031 U f)
    rw [← hx,← hy,hp, originalFoldCokerOnH031_cycle U nz, originalFoldCokerOnH031_cycle U nz,
      originalFoldCokerOnH031_cycle U nz]
    exact (congrArg (U.singular.coh.fromMap (M:=s.cokernel X.val) (N:=s.cokernel W.val)) hxy).trans
      (U.singular.coh.mul (M:=s.cokernel X.val) (N:=s.cokernel Y.val) (T:=s.cokernel W.val)
        (s.foldClosedCokerMap31 x.val x.property) (s.foldClosedCokerMap31 y.val y.property))

theorem originalFoldCokerFunctor31_read
    {X Y : (free A.normalized.potential).Obj} (f : (𝒟).ZMap X Y 0) :
    (originalFoldCokerFunctor31 U nz).map
      (show (⟨X⟩ : Table.OriginalHZeroObj31 (𝒟)) ⟶ ⟨Y⟩ from Table.degreeZero f) =
      Fibre.originalFoldCokerArrow31 U.singular s f.val f.property :=
  originalFoldCokerOnH031_cycle U nz f

#print axioms originalFoldCokerFunctor31
#print axioms originalFoldCokerFunctor31_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
