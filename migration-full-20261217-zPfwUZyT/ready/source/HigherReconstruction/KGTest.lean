import HigherReconstruction.KGMap

/-! Quasi-isomorphism test in source coordinates. Boundaries remain the actual image from one degree lower. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

attribute [local instance] ring alg

namespace Sheet
variable {A} {P : COS.AlgebraDG k} (s : Sheet A P)

structure Test : Prop where
  lift : ∀ n (y : P.T), y ∈ P.W (n+1) → P.d y = 0 →
    ∃ x : A.c.X (n+1), A.c.d (n+1) x = 0 ∧ ∃ w ∈ P.W n, s.a (n+1) x + P.d w = y
  detect : ∀ n (x : A.c.X (n+1)), A.c.d (n+1) x = 0 →
    (∃ w ∈ P.W n, P.d w = s.a (n+1) x) → ∃ z, A.c.d n z = x

theorem Test.quasi (h : s.Test) : s.arrow.QuasiIso := by
  intro i
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, i=n+1 := ⟨i-1,by omega⟩
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := (At.boundaries (W A) (d A) (n+1)).mkQ_surjective x
    rw [s.arrow.onH_mk,At.zero_iff,add_sub_cancel_right] at hx
    rw [At.zero_iff,add_sub_cancel_right]
    obtain ⟨w,hw,ew⟩ := hx
    obtain ⟨a,ea⟩ := x.property.1
    change P.d w = s.morph x.val at ew
    rw [← ea,s.on_put] at ew
    have ha : d A x.val = 0 := x.property.2
    rw [← ea,d_put,← map_zero (put A (n+1+1))] at ha
    obtain ⟨b,hb⟩ := h.detect n a (put_inj A _ ha) ⟨w,hw,ew⟩
    exact ⟨put A n b,⟨b,rfl⟩,by rw [d_put,hb,ea]⟩
  · intro y
    obtain ⟨y,rfl⟩ := (At.boundaries P.W P.d (n+1)).mkQ_surjective y
    obtain ⟨a,ha,w,hw,ew⟩ := h.lift n y.val y.property.1 y.property.2
    let x : At.cycles (W A) (d A) (n+1) :=
      ⟨put A _ a,⟨a,rfl⟩,show d A (put A _ a) = 0 by rw [d_put,ha,map_zero]⟩
    refine ⟨(At.boundaries (W A) (d A) (n+1)).mkQ x,?_⟩
    rw [s.arrow.onH_mk,eq_comm,← sub_eq_zero,← map_sub,At.zero_iff,add_sub_cancel_right]
    refine ⟨w,hw,?_⟩
    change P.d w = y.val - s.morph (put A _ a)
    rw [s.on_put,← ew,add_sub_cancel_left]

def edge (h : s.Test) : COS.Edge (dg A) P := ⟨s.arrow,h.quasi s⟩

#print axioms Test.quasi
#print axioms edge
end Sheet

end HigherReconstruction.PointRecovery.Morita.Assemble
