import HigherReconstruction.DiagonalSupportExtension
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


structure Even (U : Probe A p) where
  v : Module.End (Periodic A) U.space
  grade : ∀ n x, x ∈ U.obj.part n → v x ∈ U.obj.part n
  comm : ∀ x, v (U.obj.D x) = U.obj.D (v x)
namespace Even
variable (e : Even U)

def entry : Extension U (U.shift (-1)) where
  f := e.v
  grade n x hx := by
    change e.v x ∈ U.obj.part (n+1 + -1)
    rw [show n + 1 + -1 = n by omega]
    exact e.grade n x hx
  anti x := by
    change e.v (U.obj.D x) + -(U.obj.D (e.v x)) = 0
    rw [e.comm,add_neg_cancel]
abbrev cone := e.entry.join

def link : Extension e.cone e.cone where
  f := (0 : (U.space × U.space) →ₗ[Periodic A] U.space).prod
    (LinearMap.fst _ U.space U.space)
  grade n x hx := by
    refine ⟨(U.obj.part _).zero_mem,?_⟩
    change x.1 ∈ U.obj.part (n+1 + -1)
    rw [show n + 1 + -1 = n by omega]
    exact hx.1
  anti x := by
    change ((0 : U.space),U.obj.D x.1) +
      (U.obj.D 0, e.v 0 + -(U.obj.D x.1)) = 0
    simp
abbrev double := e.link.join

theorem build {K : Probe A p} (h : Generated K U) : Generated K e.cone :=
  .extension e.entry h (.shift (-1) h)

#print axioms link
#print axioms build
end Even
end Cones
end HigherReconstruction.PointRecovery
end
