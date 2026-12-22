import HigherReconstruction.DiagonalSupportThick
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


variable {r s : A}

def shifted (n : ℤ) (h : Kills U.obj r) : Kills (U.shift n).obj r where
  H := twist n h.H
  degree m x hx := by
    have e := h.degree (m+n) x hx
    rw [show m+n-1=m-1+n by omega] at e
    change twist n h.H x ∈ U.obj.part (m-1+n)
    unfold twist
    split
    · exact e
    · exact Submodule.neg_mem _ e
  eqn x := by
    change twist n U.obj.D (twist n h.H x) + twist n h.H (twist n U.obj.D x) = r • (x : U.space)
    unfold twist
    split
    · exact h.eqn x
    · simp only [LinearMap.neg_apply,map_neg,neg_neg]
      exact h.eqn x

/-- In a cone with connecting matrix e, the lower left entry of a
null homotopy for rs is -g⋅e⋅h, not 0. -/
def homotopy (e : Extension U V) (h : Kills U.obj r) (g : Kills V.obj s) :
    Module.End (Periodic A) (U.space × V.space) :=
  let L := LinearMap.fst (Periodic A) U.space V.space
  let R := LinearMap.snd (Periodic A) U.space V.space
  (s • (h.H.comp L)).prod (r • (g.H.comp R) - g.H.comp (e.f.comp (h.H.comp L)))

theorem blocks (e : Extension U V) (h : Kills U.obj r) (g : Kills V.obj s) (x y) :
    homotopy e h g (x,y) = (s • h.H x, r • g.H y - g.H (e.f (h.H x))) := rfl

#print axioms shifted
#print axioms blocks
end Cones
end HigherReconstruction.PointRecovery
end
