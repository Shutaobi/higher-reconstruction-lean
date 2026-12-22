import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw
import HigherReconstruction.DiagonalBRTVSYStalkOrdinaryConeKernelQuasi31
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-! The actual source leg of Chen--Wang on stalks preserves the exact
sequence of the literal kernel of a surjective module arrow. The splitting
is only k-linear, and is propagated by the same reduced left tensors as
the normalized source. It is not a splitting of the bar differential
and does not imply the kernel has a finite projective resolution. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
open StalkBounded (ordinaryKernelCoh31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}
variable (f : M.M →ₗ[R] N.M) (hFin : Module.Finite R (LinearMap.ker f))
local notation "K₀" => ordinaryKernelCoh31 f hFin

def kernelIncl31 : (K₀).M →ₗ[R] M.M := (LinearMap.ker f).subtype

abbrev stageF31 (p : ℕ) : Row k M N p := atStage k (M:=M) (N:=N) p f

abbrev stageJ31 (p : ℕ) : Row k K₀ M p :=
  atStage k (M:=K₀) (N:=M) p (kernelIncl31 f hFin)

structure StageSplit31 (p : ℕ) where
  back : Row k N M p
  projection : Row k M K₀ p
  onto : (stageF31 k f p).comp back = LinearMap.id
  into : projection.comp (stageJ31 k f hFin p) = LinearMap.id
  decomposition : (stageJ31 k f hFin p).comp projection +
    back.comp (stageF31 k f p) = LinearMap.id

private theorem stage_split_zero31 (honto : Function.Surjective f) :
    Nonempty (StageSplit31 k f hFin 0) := by
  let F : Row k M N 0 := stageF31 k f 0
  let J : Row k K₀ M 0 := stageJ31 k f hFin 0
  have hs : Function.Surjective F := honto
  letI : Module.Projective k (stage k N 0) :=
    Module.Projective.of_basis (Basis.ofVectorSpace k (stage k N 0))
  obtain ⟨s, hS⟩ := Module.projective_lifting_property F
    (LinearMap.id : Row k N N 0) hs
  let d : Row k M M 0 := LinearMap.id - s.comp F
  have hd (x : stage k M 0) : f (show M.M from d x) = 0 := by
    have hh : F (s (F x)) = F x := LinearMap.congr_fun hS (F x)
    change F (x - s (F x)) = 0
    rw [map_sub, hh, sub_self]
  let r : Row k M K₀ 0 := {
    toFun := fun x => ⟨d x, LinearMap.mem_ker.mpr (hd x)⟩
    map_add' := by
      intro x y
      exact Subtype.ext (d.map_add x y)
    map_smul' := by
      intro a x
      exact Subtype.ext (d.map_smul a x) }
  refine ⟨⟨s, r, hS, ?_, ?_⟩⟩
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change J x - s (F (J x)) = J x
    let x₀ : LinearMap.ker f := x
    have hx : F (J x) = 0 := LinearMap.mem_ker.mp x₀.property
    rw [hx, map_zero, sub_zero]
  · apply LinearMap.ext
    intro x
    change (x - s (F x)) + s (F x) = x
    exact sub_add_cancel _ _

theorem stage_split31 (honto : Function.Surjective f) (p : ℕ) :
    Nonempty (StageSplit31 k f hFin p) := by
  induction p with
  | zero => exact stage_split_zero31 k f hFin honto
  | succ p ih =>
    obtain ⟨S⟩ := ih
    refine ⟨⟨transition k p S.back, transition k p S.projection, ?_, ?_, ?_⟩⟩
    · change (transition k p (stageF31 k f p)).comp (transition k p S.back) = LinearMap.id
      rw [← transition_comp, S.onto, transition_id]
    · change (transition k p S.projection).comp
        (transition k p (stageJ31 k f hFin p)) = LinearMap.id
      rw [← transition_comp, S.into, transition_id]
    · change (transition k p (stageJ31 k f hFin p)).comp (transition k p S.projection) +
        (transition k p S.back).comp (transition k p (stageF31 k f p)) = LinearMap.id
      rw [← transition_comp, ← transition_comp, ← map_add, S.decomposition, transition_id]

theorem stage_kernel_composite_zero31 (p : ℕ) :
    (stageF31 k f p).comp (stageJ31 k f hFin p) = 0 := by
  have h : f.comp (kernelIncl31 f hFin) = 0 :=
    LinearMap.ext fun x => LinearMap.mem_ker.mp x.property
  change (atStage k p f).comp (atStage k p (kernelIncl31 f hFin)) = 0
  rw [← atStage_comp, h, map_zero]

#print axioms stage_split31
#print axioms stage_kernel_composite_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
end
