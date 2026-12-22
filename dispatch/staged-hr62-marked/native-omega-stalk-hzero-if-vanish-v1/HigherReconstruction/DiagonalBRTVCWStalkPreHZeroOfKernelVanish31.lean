import HigherReconstruction.DiagonalBRTVCWExactStageAdjacent31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularStalkPreExact31

/-! Stage H⁰ precomposition for the designated type of actual stalk map.
The two stated vanishing inputs refer to the true Ω-stage on its literal
kernel. Neither a finite projective resolution nor the corresponding
large-stage vanishing is inferred merely from finite generation. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
open DiagonalTower (Chain)
open DiagonalClasses (H onH cycles cls cls_eq)
open DiagonalEnriched (boundaries boundary_at)
open StalkBounded (object ordinaryKernelCoh31)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularPreStage (preChain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N T : Coh R}

def stalkPreChain31 (f : M.M →ₗ[R] N.M) (t : ℕ) :
    Chain (stageComplex k (object N) (object T) t) (stageComplex k (object M) (object T) t) :=
  preChain k (A:=object M) (B:=object N) (C:=object T) (StalkComplex.morphism f) t

variable (f : M.M →ₗ[R] N.M) (hFin : Module.Finite R (LinearMap.ker f))
local notation "K₀" => ordinaryKernelCoh31 f hFin
local notation "Yₖ" t => stageComplex k (object K₀) (object T) t

private theorem boundary_of_trivialH31 (D : DiagonalTower.Cochain.{u,u} k) (q : ℤ)
    (h : Subsingleton (H D q)) (z : D.X q) (hz : D.d q z = 0) : z ∈ boundaries D q := by
  letI := h
  have h' := (cls_eq (⟨z,hz⟩ : cycles D q) 0).1 (Subsingleton.elim _ _)
  change z - 0 ∈ boundaries D q at h'
  rwa [sub_zero] at h'

theorem stalkPreOnH_hZero_bij_of_kernel_vanish31 (hf : Function.Surjective f) (t : ℕ)
    (low : Subsingleton (H (Yₖ t) (-1))) (high : Subsingleton (H (Yₖ t) 0)) :
    Function.Bijective (onH (stalkPreChain31 k (T:=T) f t) 0) :=
  CWExactStage31.onH_bij_of_exact_and_adjacent_vanish31
    (stalkPreChain31 k (T:=T) f t) (stalkPreChain31 k (M:=K₀) (T:=T) (kernelIncl31 f hFin) t)
    (fun q => stalkPre_injective31 k (T:=T) f hFin hf q t)
    (fun q => stalkPre_kernel_surjective31 k (T:=T) f hFin hf q t)
    (fun q a => stalkPre_kernel_exact31 k (T:=T) f hFin hf q t a)
    (-2)
    (fun z hz => (boundary_at (D:=Yₖ t) (n:=(-2)) z).1 (boundary_of_trivialH31 k (Yₖ t) (-1) low z hz))
    (fun z hz => (boundary_at (D:=Yₖ t) (n:=(-1)) z).1 (boundary_of_trivialH31 k (Yₖ t) 0 high z hz))

#print axioms stalkPreOnH_hZero_bij_of_kernel_vanish31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
end
