import HigherReconstruction.DiagonalBRTVCWSourceKernelStageSplit31

/-! Contravariant exactness for the three literal normalized stalk rows
at arbitrary arity p and target Ω-stage t. The maps are precisely
precomposition by the actual atStage of the original map and its kernel
inclusion. Only degreewise exactness is asserted here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
open StalkBounded (ordinaryKernelCoh31)
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N T : Coh R}
variable (f : M.M →ₗ[R] N.M)

def rowPre31 (p t : ℕ) : RowAt k N T p t →ₗ[k] RowAt k M T p t where
  toFun g := g.comp (stageF31 k f p)
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

variable (hFin : Module.Finite R (LinearMap.ker f))
local notation "K₀" => ordinaryKernelCoh31 f hFin

theorem rowPre_injective31 (honto : Function.Surjective f) (p t : ℕ) :
    Function.Injective (rowPre31 k (T:=T) f p t) := by
  obtain ⟨S⟩ := stage_split31 k f hFin honto p
  intro g h e
  change g.comp (stageF31 k f p) = h.comp (stageF31 k f p) at e
  have h' := congrArg (fun l : RowAt k M T p t => l.comp S.back) e
  simpa only [LinearMap.comp_assoc, S.onto, LinearMap.comp_id] using h'

theorem rowPre_kernel_surjective31 (honto : Function.Surjective f) (p t : ℕ) :
    Function.Surjective (rowPre31 k (M:=K₀) (N:=M) (T:=T) (kernelIncl31 f hFin) p t) := by
  obtain ⟨S⟩ := stage_split31 k f hFin honto p
  intro g
  refine ⟨g.comp S.projection, ?_⟩
  change (g.comp S.projection).comp (stageJ31 k f hFin p) = g
  rw [LinearMap.comp_assoc, S.into, LinearMap.comp_id]

theorem rowPre_kernel_exact31 (honto : Function.Surjective f) (p t : ℕ)
    (g : RowAt k M T p t) :
    rowPre31 k (M:=K₀) (N:=M) (T:=T) (kernelIncl31 f hFin) p t g = 0 ↔
      ∃ h : RowAt k N T p t, rowPre31 k f p t h = g := by
  change g.comp (stageJ31 k f hFin p) = 0 ↔
    ∃ h : RowAt k N T p t, h.comp (stageF31 k f p) = g
  constructor
  · intro hg
    obtain ⟨S⟩ := stage_split31 k f hFin honto p
    refine ⟨g.comp S.back, LinearMap.ext fun x => ?_⟩
    have hx : stageJ31 k f hFin p (S.projection x) + S.back (stageF31 k f p x) = x :=
      LinearMap.congr_fun S.decomposition x
    have h0 : g (stageJ31 k f hFin p (S.projection x)) = 0 :=
      LinearMap.congr_fun hg (S.projection x)
    have h' := congrArg (fun y : stage k M p => g y) hx
    rw [map_add, h0, zero_add] at h'
    exact h'
  · rintro ⟨h,hh⟩
    rw [← hh, LinearMap.comp_assoc, stage_kernel_composite_zero31, LinearMap.comp_zero]

#print axioms rowPre_injective31
#print axioms rowPre_kernel_surjective31
#print axioms rowPre_kernel_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
end
