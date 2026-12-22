import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceSliceRows31

/-! Exact finite slice data in homological coordinates. P_n is the
original parity free term, the cap is the original Coker C_{n+1}, and
the augmentation lands in the unaltered original Coker C_0. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

abbrev actualLiteralFreeSliceAt31 (initial : Bool) (n : ℕ) : Coh R :=
  actualLiteralPeriodicSourceMiddle31 s Q (actualLiteralConnectingParityAt31 initial n)

def actualLiteralFreeSliceProj31 (initial : Bool) (n : ℕ) :
    (actualLiteralFreeSliceAt31 s Q initial n).M →ₗ[R]
      (actualLiteralConnectingCokerAt31 s Q initial n).M :=
  actualLiteralPeriodicSourceProj31 s Q (actualLiteralConnectingParityAt31 initial n)

def actualLiteralFreeSliceCap31 (initial : Bool) (n : ℕ) :
    (actualLiteralConnectingCokerAt31 s Q initial n.succ).M →ₗ[R]
      (actualLiteralFreeSliceAt31 s Q initial n).M :=
  actualLiteralPeriodicSourceIncl31 s Q (actualLiteralConnectingParityAt31 initial n)

def actualLiteralFreeSliceDiff31 (initial : Bool) (n : ℕ) :
    (actualLiteralFreeSliceAt31 s Q initial n.succ).M →ₗ[R]
      (actualLiteralFreeSliceAt31 s Q initial n).M :=
  (actualLiteralFreeSliceCap31 s Q initial n).comp (actualLiteralFreeSliceProj31 s Q initial n.succ)

theorem actualLiteralFreeSliceAt_projective31 (initial : Bool) (n : ℕ) :
    Module.Projective R (actualLiteralFreeSliceAt31 s Q initial n).M :=
  actualLiteralPeriodicSourceMiddle_projective31 s Q (actualLiteralConnectingParityAt31 initial n)

theorem actualLiteralFreeSliceProj_surjective31 (initial : Bool) (n : ℕ) :
    Function.Surjective (actualLiteralFreeSliceProj31 s Q initial n) :=
  actualLiteralPeriodicSourceProj_surjective31 s Q (actualLiteralConnectingParityAt31 initial n)

theorem actualLiteralFreeSliceCap_injective31 [Fintype I] (a : Affine F) (initial : Bool) (n : ℕ) :
    Function.Injective (actualLiteralFreeSliceCap31 s Q initial n) :=
  actualLiteralPeriodicSourceIncl_injective31 s Q a (actualLiteralConnectingParityAt31 initial n)

theorem actualLiteralFreeSliceCap_exact31 (initial : Bool) (n : ℕ)
    (x : (actualLiteralFreeSliceAt31 s Q initial n).M) :
    actualLiteralFreeSliceProj31 s Q initial n x = 0 ↔
      ∃ z, actualLiteralFreeSliceCap31 s Q initial n z = x :=
  actualLiteralPeriodicSource_exact31 s Q (actualLiteralConnectingParityAt31 initial n) x

theorem actualLiteralFreeSliceDiff_zero_iff_proj31 [Fintype I] (a : Affine F)
    (initial : Bool) (n : ℕ) (x : (actualLiteralFreeSliceAt31 s Q initial n.succ).M) :
    actualLiteralFreeSliceDiff31 s Q initial n x = 0 ↔
      actualLiteralFreeSliceProj31 s Q initial n.succ x = 0 := by
  constructor
  · intro h
    apply actualLiteralFreeSliceCap_injective31 s Q a initial n
    exact h.trans (map_zero (actualLiteralFreeSliceCap31 s Q initial n)).symm
  · intro h
    change actualLiteralFreeSliceCap31 s Q initial n (actualLiteralFreeSliceProj31 s Q initial n.succ x) = 0
    rw [h,map_zero]

theorem actualLiteralFreeSliceDiff_exact31 [Fintype I] (a : Affine F)
    (initial : Bool) (n : ℕ) (x : (actualLiteralFreeSliceAt31 s Q initial n.succ).M) :
    actualLiteralFreeSliceDiff31 s Q initial n x = 0 ↔
      ∃ y, actualLiteralFreeSliceDiff31 s Q initial n.succ y = x := by
  rw [actualLiteralFreeSliceDiff_zero_iff_proj31 s Q a initial n x,
    actualLiteralFreeSliceCap_exact31 s Q initial n.succ x]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,hy⟩ := actualLiteralFreeSliceProj_surjective31 s Q initial n.succ.succ z
    refine ⟨y,?_⟩
    change actualLiteralFreeSliceCap31 s Q initial n.succ
      (actualLiteralFreeSliceProj31 s Q initial n.succ.succ y) = x
    rw [hy,hz]
  · rintro ⟨y,hy⟩
    exact ⟨actualLiteralFreeSliceProj31 s Q initial n.succ.succ y,hy⟩

theorem actualLiteralFreeSliceDiff_square31 [Fintype I] (a : Affine F)
    (initial : Bool) (n : ℕ) (x : (actualLiteralFreeSliceAt31 s Q initial n.succ.succ).M) :
    actualLiteralFreeSliceDiff31 s Q initial n (actualLiteralFreeSliceDiff31 s Q initial n.succ x) = 0 :=
  (actualLiteralFreeSliceDiff_exact31 s Q a initial n _).mpr ⟨x,rfl⟩

theorem actualLiteralFreeSliceDiff_cap31 [Fintype I] (a : Affine F)
    (initial : Bool) (n : ℕ) (x : (actualLiteralConnectingCokerAt31 s Q initial n.succ.succ).M) :
    actualLiteralFreeSliceDiff31 s Q initial n (actualLiteralFreeSliceCap31 s Q initial n.succ x) = 0 :=
  (actualLiteralFreeSliceDiff_zero_iff_proj31 s Q a initial n _).mpr
    ((actualLiteralFreeSliceCap_exact31 s Q initial n.succ _).mpr ⟨x,rfl⟩)

theorem actualLiteralFreeSliceAug_exact31 (initial : Bool)
    (x : (actualLiteralFreeSliceAt31 s Q initial 0).M) :
    actualLiteralFreeSliceProj31 s Q initial 0 x = 0 ↔
      ∃ y, actualLiteralFreeSliceDiff31 s Q initial 0 y = x := by
  rw [actualLiteralFreeSliceCap_exact31 s Q initial 0 x]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,hy⟩ := actualLiteralFreeSliceProj_surjective31 s Q initial 1 z
    refine ⟨y,?_⟩
    change actualLiteralFreeSliceCap31 s Q initial 0
      (actualLiteralFreeSliceProj31 s Q initial 1 y) = x
    rw [hy,hz]
  · rintro ⟨y,hy⟩
    exact ⟨actualLiteralFreeSliceProj31 s Q initial 1 y,hy⟩

#print axioms actualLiteralFreeSliceAt_projective31
#print axioms actualLiteralFreeSliceCap_exact31
#print axioms actualLiteralFreeSliceDiff_exact31
#print axioms actualLiteralFreeSliceDiff_square31
#print axioms actualLiteralFreeSliceDiff_cap31
#print axioms actualLiteralFreeSliceAug_exact31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
