import HigherReconstruction.DiagonalBRTVNativeFreeCoverStalkNegOneQPerfIso31

/-! A regular scalar on the given quotient module preserves the
intersection with the actual kernel. The multiples are the ranges of
the original scalar maps, as in the frozen regular-element Cut. No
depth of the ambient ring or injectivity on the free module is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u v w

theorem nativeKernelLsmul_range_inter31 {R : Type u} [CommRing R]
    {E : Type v} [AddCommGroup E] [Module R E]
    {M : Type w} [AddCommGroup M] [Module R M]
    (p : E →ₗ[R] M) (y : R) (hy : Function.Injective (fun z : M => y • z)) :
    LinearMap.ker p ⊓ LinearMap.range (LinearMap.lsmul R E y) =
      LinearMap.range ((LinearMap.ker p).subtype.comp
        (LinearMap.lsmul R (LinearMap.ker p : Type v) y)) := by
  ext z
  constructor
  · intro hz
    change z ∈ LinearMap.ker p ∧ z ∈ LinearMap.range (LinearMap.lsmul R E y) at hz
    obtain ⟨x,hx⟩ := hz.2
    change y • x = z at hx
    have hpx : p x = 0 := hy (calc
      y • p x = p (y • x) := (p.map_smul y x).symm
      _ = p z := congrArg p hx
      _ = 0 := LinearMap.mem_ker.mp hz.1
      _ = y • (0 : M) := (smul_zero y).symm)
    exact ⟨⟨x, LinearMap.mem_ker.mpr hpx⟩, hx⟩
  · rintro ⟨x,hx⟩
    change y • x.val = z at hx
    change z ∈ LinearMap.ker p ∧ z ∈ LinearMap.range (LinearMap.lsmul R E y)
    refine ⟨LinearMap.mem_ker.mpr ?_, ⟨x.val,hx⟩⟩
    rw [← hx, map_smul, LinearMap.mem_ker.mp x.property, smul_zero]

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem actualNativeFreeCoverKernelLsmul_range_inter31 (M : Coh R) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] M.M) (y : R)
    (hy : Function.Injective (fun z : M.M => y • z)) :
    LinearMap.ker p ⊓ LinearMap.range (LinearMap.lsmul R (Fin m → R) y) =
      LinearMap.range ((LinearMap.ker p).subtype.comp
        (LinearMap.lsmul R (actualNativeFreeCoverKernel31 M p).M y)) :=
  nativeKernelLsmul_range_inter31 p y hy

#print axioms nativeKernelLsmul_range_inter31
#print axioms actualNativeFreeCoverKernelLsmul_range_inter31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
