import HigherReconstruction.DiagonalBRTVCWFirstYStalkLinear

/-! Exact inverse maps on cycles before passing to the native first
Yoneda H⁰ quotient on degree-zero stalks. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkCycles
open DiagonalClasses (cycles)
open StalkBounded (object)
open FirstYStalkLinear (stalkCochain stalk_d_read)
open FirstThetaStalkSupport (degreeZeroEquiv degreeOne_ext)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def readCycle (M N : Coh R) :
    cycles (stalkCochain k M N) 0 →ₗ[k] FirstTheta.Closed k M N where
  toFun z := ⟨z.val 0 0, LinearMap.mem_ker.mpr (by
    have hz : (stalkCochain k M N).d 0 z.val = 0 := LinearMap.mem_ker.mp z.property
    have hr := congrArg (fun g : (stalkCochain k M N).X (0+1) => g 1 0) hz
    exact (stalk_d_read k (M:=M) (N:=N) z.val).symm.trans hr)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem readCycle_val (M N : Coh R) (z : cycles (stalkCochain k M N) 0) :
    (readCycle k M N z).val = z.val 0 0 := rfl

private theorem extension_closed (M N : Coh R) (a : FirstTheta.Closed k M N) :
    (stalkCochain k M N).d 0 ((degreeZeroEquiv k M N).symm a.val) = 0 := by
  let x : (stalkCochain k M N).X 0 := (degreeZeroEquiv k M N).symm a.val
  have hx : x 0 0 = a.val := (degreeZeroEquiv k M N).apply_symm_apply a.val
  have hz : outgoingZero k (M:=M) (N:=N) (x 0 0) = 0 := by
    rw [hx]
    exact LinearMap.mem_ker.mp a.property
  have hread : (stalkCochain k M N).d 0 x 1 0 = 0 :=
    (stalk_d_read k (M:=M) (N:=N) x).trans hz
  exact degreeOne_ext k (M:=M) (N:=N)
    (a:=(stalkCochain k M N).d 0 x) (b:=0) hread

def extendCycle (M N : Coh R) :
    FirstTheta.Closed k M N →ₗ[k] cycles (stalkCochain k M N) 0 where
  toFun a := ⟨(degreeZeroEquiv k M N).symm a.val,
    LinearMap.mem_ker.mpr (extension_closed k M N a)⟩
  map_add' a b := Subtype.ext ((degreeZeroEquiv k M N).symm.map_add a.val b.val)
  map_smul' c a := Subtype.ext ((degreeZeroEquiv k M N).symm.map_smul c a.val)

theorem extend_read_cycle (M N : Coh R) (z : cycles (stalkCochain k M N) 0) :
    extendCycle k M N (readCycle k M N z) = z :=
  Subtype.ext ((degreeZeroEquiv k M N).symm_apply_apply z.val)

theorem read_extend_cycle (M N : Coh R) (a : FirstTheta.Closed k M N) :
    readCycle k M N (extendCycle k M N a) = a :=
  Subtype.ext ((degreeZeroEquiv k M N).apply_symm_apply a.val)

#print axioms extend_read_cycle
#print axioms read_extend_cycle
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkCycles
end
