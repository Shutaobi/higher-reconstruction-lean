import HigherReconstruction.DiagonalBRTVPresentation
import HigherReconstruction.DiagonalBRTVOrthogonal

/-! A genuinely marked cone in the original S: the cone of the
original PV stabilization arrow is contractible in the same model.
This does not identify the image of the bounded source cone. -/

noncomputable section
universe u v w
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower
open DiagonalClasses (pick cls_pick)
open DiagonalTriangle ConeTransport
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} {f : L.ZMap X Y 0}

theorem HasCone.ident_zero_of_invertible31 (hf : HasCone f Z)
    (hi : L.Invertible (degreeZero f)) : L.ident Z = 0 := by
  obtain ⟨c,rfl,hc⟩ := hf
  obtain ⟨g,ha,hb⟩ := hi
  let m : L.Match X Y :=
    ⟨c.f,pick _ 0 g,(by rw [degreeZero,cls_pick]; exact ha),
      (by rw [show degreeZero (pick (L.hom Y X) 0 g) = g from cls_pick g]; exact hb)⟩
  have hd : Acyclic (L.hom Z Z) :=
    (acyclic_cone _ (m.post_quasi Z)).of_quasi _ (hc Z)
  exact Detection.all_zero hd (L.ident Z)

#print axioms HasCone.ident_zero_of_invertible31
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (pick cls_pick)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

local notation "s" => Source.presentation A e
local notation "ST" => U.singular.model.dg
local notation "b₀" => A.normalized.chart.hb
local notation "C₀" => U.singular.coh.atModule (s.cokernel (point b₀))
local notation "K₀" => U.singular.coh.atModule (Coh.residue R)

abbrev selectedPVAlphaClass31 : (ST).Hom C₀ K₀ 0 :=
  U.singular.coh.fromMap (M:=s.cokernel (point b₀)) (N:=Coh.residue R)
    (s.comparison A.normalized.chart.h b₀)

def selectedPVAlphaLift31 : (ST).ZMap C₀ K₀ 0 :=
  pick ((ST).hom C₀ K₀) 0 (selectedPVAlphaClass31 U)

theorem selectedPVAlphaLift_cls31 :
    Table.degreeZero (selectedPVAlphaLift31 U) = selectedPVAlphaClass31 U :=
  cls_pick _

theorem selectedPVAlphaLift_cone31 (nz : A.potential ≠ 0) :
    ∃ T : U.singular.model.Obj, Table.HasCone (selectedPVAlphaLift31 U) T ∧ (ST).ident T = 0 := by
  obtain ⟨T,hT⟩ := (U.comparison.all_pre nz).2 C₀ K₀ (selectedPVAlphaLift31 U)
  refine ⟨T,hT,hT.ident_zero_of_invertible31 ?_⟩
  rw [selectedPVAlphaLift_cls31]
  exact U.pv (parameters k I) (A.preserves_nonzero nz) A.normalized.chart.h _ b₀

#print axioms selectedPVAlphaClass31
#print axioms selectedPVAlphaLift_cls31
#print axioms selectedPVAlphaLift_cone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
