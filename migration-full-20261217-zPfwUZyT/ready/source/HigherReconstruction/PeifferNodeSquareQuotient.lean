import HigherReconstruction.PeifferNodeSplitDisk

/-! # The completed invariant ring in named split coordinates -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries Division
universe u
variable (k : Type u) [Field k]
def quadIdeal := Ideal.span {quad k}
abbrev QuadRing := MvPowerSeries (Axes k) k ⧸ quadIdeal k

theorem image : (equation (PowerSeries.X:PowerSeries (O k))).map
    (coordinates k).toRingHom = quadIdeal k := by
  rw [equation,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun h : MvPowerSeries (Axes k) k => Ideal.span {h}) (transformed k)

def transport : Surface k ≃ₐ[k] QuadRing k :=
  Ideal.quotientEquivAlg _ _ (coordinates k) (image k).symm

theorem transport_mk (x : Residual.Disk k) : transport k (π PowerSeries.X x) =
    Ideal.Quotient.mk (quadIdeal k) (coordinates k x) := rfl

variable [NeZero (2:k)]

def full : Fixed k ≃ₐ[k] QuadRing k := (hypersurface k).symm.trans (transport k)

theorem u_formula : full k (reflection k).u = Ideal.Quotient.mk (quadIdeal k) (X (y k)) := by
  rw [←on_u,full,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,transport_mk,coord_u]

theorem v_formula : full k (reflection k).v = -Ideal.Quotient.mk (quadIdeal k) (X (z k)) := by
  rw [←on_v,full,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,transport_mk,coord_v,map_neg]

theorem w_formula : full k (reflection k).w = Ideal.Quotient.mk (quadIdeal k) (X (sq k)) := by
  rw [←on_w,full,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,transport_mk,coord_w]

#print axioms full
#print axioms v_formula
end HigherReconstruction.ResidueDual.Node.Chart
