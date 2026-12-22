import HigherReconstruction.DiagonalBRTVCWFirstYStalkCycles

/-! The actual first Yoneda H⁰ quotient on the native stalks. The
linear cycle comparison and zero-boundary fact are each isolated
before proving this quotient equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkHZero
open DiagonalTower (Chain)
open DiagonalClasses (H cycles exacts cls)
open StalkBounded (object)
open FirstYStalkLinear (stalkCochain boundary_zero)
open FirstYStalkCycles (readCycle readCycle_val extendCycle extend_read_cycle read_extend_cycle)
open FirstThetaStalkSupport (boundedTheta_read)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private def readClass (M N : Coh R) :
    H (stalkCochain k M N) 0 →ₗ[k] FirstTheta.Closed k M N :=
  (exacts (stalkCochain k M N) 0).liftQ (readCycle k M N) (by
    intro z hz
    apply LinearMap.mem_ker.mpr
    have hz0 : z = 0 := Subtype.ext (boundary_zero k (M:=M) (N:=N) z.val hz)
    rw [hz0, map_zero])

private theorem readClass_cls (M N : Coh R) (z : cycles (stalkCochain k M N) 0) :
    readClass k M N (cls (stalkCochain k M N) 0 z) = readCycle k M N z := rfl

def hZeroEquiv (M N : Coh R) : H (stalkCochain k M N) 0 ≃ₗ[k] FirstTheta.Closed k M N where
  toFun := readClass k M N
  invFun := (cls (stalkCochain k M N) 0).comp (extendCycle k M N)
  left_inv z := by
    obtain ⟨y, rfl⟩ := (exacts (stalkCochain k M N) 0).mkQ_surjective z
    change cls (stalkCochain k M N) 0 (extendCycle k M N
      (readClass k M N (cls (stalkCochain k M N) 0 y))) = cls (stalkCochain k M N) 0 y
    rw [readClass_cls, extend_read_cycle]
  right_inv a := by
    change readClass k M N (cls (stalkCochain k M N) 0 (extendCycle k M N a)) = a
    rw [readClass_cls, read_extend_cycle]
  map_add' := (readClass k M N).map_add
  map_smul' := (readClass k M N).map_smul

/-- The recovered row is the very same first Theta, not its
conjugate by a chosen source or target equivalence. -/
theorem hZeroEquiv_theta {M N : Coh R} (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    hZeroEquiv k M N (BoundedFirstY.thetaClass k (A:=object M) (B:=object N) f) =
      FirstTheta.thetaChain k f := by
  calc
    _ = readCycle k M N (BoundedFirstY.thetaCycle k (A:=object M) (B:=object N) f) :=
      readClass_cls k M N _
    _ = _ := by
      apply Subtype.ext
      calc
        _ = (BoundedFirstY.thetaCycle k (A:=object M) (B:=object N) f).val 0 0 :=
          readCycle_val k M N _
        _ = BoundedTheta.thetaChain k (A:=object M) (B:=object N) f 0 0 :=
          congrArg (fun g : (stalkCochain k M N).X 0 => g 0 0)
            (BoundedFirstY.thetaCycle_val k (A:=object M) (B:=object N) f)
        _ = _ := boundedTheta_read k f

#print axioms hZeroEquiv
#print axioms hZeroEquiv_theta
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkHZero
end
