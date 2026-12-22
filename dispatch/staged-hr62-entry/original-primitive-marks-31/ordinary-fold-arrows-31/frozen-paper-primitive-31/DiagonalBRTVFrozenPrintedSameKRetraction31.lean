import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKClosed31

/-! The selected i,p lifts are an actual homotopy retract in the same
marked stitch. The homotopy is derived by the checked quasi-fully
faithful left leg, not supplied as an external hypothesis. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries DiagonalEnriched
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls cls_eq cls_pick onH onH_cls onH_bij)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem frozenPrintedSameKRetractBoundary31 (nz : A.potential ≠ 0) :
    ∃ (i : (frozenPrintedSameKBridge31 U nz).ZMap false true 0)
      (p : (frozenPrintedSameKBridge31 U nz).ZMap true false 0),
      ((Table.Stitch.left (frozenPrintedSameKMatch31 U nz)).f false true).app 0 i.val =
          (frozenPrintedSameKIncLeft31 U).val ∧
      ((Table.Stitch.right (frozenPrintedSameKMatch31 U nz)).f false true).app 0 i.val =
          (frozenPrintedSameKIncRight31 U nz).val ∧
      ((Table.Stitch.left (frozenPrintedSameKMatch31 U nz)).f true false).app 0 p.val =
          (frozenPrintedSameKRetLeft31 U).val ∧
      ((Table.Stitch.right (frozenPrintedSameKMatch31 U nz)).f true false).app 0 p.val =
          (frozenPrintedSameKRetRight31 U nz).val ∧
      ∃ h : ((frozenPrintedSameKBridge31 U nz).hom false false).X (-1),
        ((frozenPrintedSameKBridge31 U nz).hom false false).d (-1) h =
          ((frozenPrintedSameKBridge31 U nz).zcomp (zero_add (0 : ℤ)) p i).val -
            (frozenPrintedSameKBridge31 U nz).id false := by
  obtain ⟨i,hi,hi'⟩ := frozenPrintedSameKInc_lift31 U nz
  obtain ⟨p,hp,hp'⟩ := frozenPrintedSameKRet_lift31 U nz
  refine ⟨i,p,hi,hi',hp,hp',?_⟩
  let B := frozenPrintedSameKBridge31 U nz
  let S := U.singular.model.dg.full (frozenPrintedSameKLeft31 U)
  let F := Table.Stitch.left (frozenPrintedSameKMatch31 U nz)
  let e₀ := zero_add (0 : ℤ)
  have h₁ : onH (F.f false true) 0 (Table.degreeZero i) = frozenPrintedP0IncS31 U :=
    (onH_cls (F.f false true) 0 i).trans
      ((congrArg (cls (S.hom false true) 0) (Subtype.ext hi)).trans (cls_pick _))
  have h₂ : onH (F.f true false) 0 (Table.degreeZero p) = frozenPrintedP0RetS31 U :=
    (onH_cls (F.f true false) 0 p).trans
      ((congrArg (cls (S.hom true false) 0) (Subtype.ext hp)).trans (cls_pick _))
  have hb : B.comp e₀ (Table.degreeZero p) (Table.degreeZero i) = B.ident false := by
    apply (onH_bij (F.f false false) (F.quasi false false) 0).injective
    rw [F.composition, F.identity, h₁, h₂]
    exact frozenPrintedP0RetIncS31 U
  have hc : cls (B.hom false false) 0 (B.zcomp e₀ p i) =
      cls (B.hom false false) 0 ⟨B.id false,B.closed false⟩ :=
    (B.comp_cls e₀ p i).symm.trans hb
  exact (boundary_at (D := B.hom false false) (n := (-1 : ℤ)) _).mp ((cls_eq _ _).mp hc)

#print axioms frozenPrintedSameKRetractBoundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
