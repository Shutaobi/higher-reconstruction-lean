import HigherReconstruction.PaperJoins.Sec051NativeFrameRelations

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.OriginalSyzygyQuotientPC
universe u

section Representations
variable (T X Y : Type u) [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]

def sourceMk : (X →ₗ[T] Y) →ₗ[T] kernelStableModel T X Y := (LinearMap.range (E T X Y)).mkQ

theorem sourceMk_onto : Function.Surjective (sourceMk T X Y) :=
  (LinearMap.range (E T X Y)).mkQ_surjective

theorem sourceInduction {P : kernelStableModel T X Y → Prop}
    (h : ∀ w, P (sourceMk T X Y w)) (z : kernelStableModel T X Y) : P z := by
  obtain ⟨w,hw⟩ := sourceMk_onto T X Y z
  exact hw ▸ h w

def underlyingMk : (X →ₗ[T] Y) →ₗ[T] StableHom T X Y := (nulls T X Y).mkQ

theorem underlyingMk_descend (v : X →ₗ[T] Y) : underlyingMk T X Y v = descend v := rfl

variable {Y} {N : Type u} [AddCommGroup N] [Module T N]

def quotientRead (e : Y ≃ₗ[T] N) : kernelStableModel T X Y ≃ₗ[T] StableHom T X N :=
  nativeQuotientEquiv (postEquiv T X e) (LinearMap.range (E T X Y)) (nulls T X N) (by
    intro x
    rw [nativeNulls_eq_range T X N]
    exact post_mem_range_iff T X e x)

theorem quotientRead_mk (e : Y ≃ₗ[T] N) (z : X →ₗ[T] Y) :
    quotientRead T X e (sourceMk T X Y z) = underlyingMk T X N (e.toLinearMap.comp z) := rfl

variable {F : Type u} [AddCommGroup F] [Module T F]
theorem actionOnSourceMk (p : F →ₗ[T] Y) (a : Module.End T Y) (g : Module.End T F)
    (hg : p.comp g = a.comp p) (b : Module.End T X) (z : X →ₗ[T] LinearMap.ker p) :
    actionStable T X p p a g hg b (sourceMk T X (LinearMap.ker p) z) =
      sourceMk T X (LinearMap.ker p) (((omega T p p a g hg).comp z).comp b) := rfl

end Representations

section NativeFrame
variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)

def frameRead :
    kernelStableModel R M (LinearMap.ker U.cover.p) ≃ₗ[R] StableHom R M U.syz :=
  quotientRead R M (syzKer U).symm

theorem frameRead_mk (z : M →ₗ[R] LinearMap.ker U.cover.p) :
    frameRead U (sourceMk R M (LinearMap.ker U.cover.p) z) =
      underlyingMk R M U.syz ((syzKer U).symm.toLinearMap.comp z) :=
  quotientRead_mk R M (syzKer U).symm z

def coverBasis (T : Type u) [CommRing T] (d : ℕ) :
    Module.Basis (Module.Free.ChooseBasisIndex T (Fin d → T)) T (Fin d → T) :=
  Module.Free.chooseBasis T (Fin d → T)

def readEval : LinearMap.ker (E R M M) ≃ₗ[R] StableHom R M U.syz :=
  (stableEquiv R M (coverBasis R n) U.cover.p U.cover.onto).symm.trans (frameRead U)

theorem readEval_stable (z : kernelStableModel R M (LinearMap.ker U.cover.p)) :
    readEval U (stableEquiv R M (coverBasis R n) U.cover.p U.cover.onto z) = frameRead U z :=
  congrArg (frameRead U) ((stableEquiv R M (coverBasis R n) U.cover.p U.cover.onto).symm_apply_apply z)

def coverLift (a : Module.End R M) : Module.End R (Fin n → R) :=
  liftFree R (coverBasis R n) U.cover.p U.cover.p U.cover.onto a

theorem coverLift_square (a : Module.End R M) : U.cover.p.comp (coverLift U a) = a.comp U.cover.p :=
  liftFree_square R (coverBasis R n) U.cover.p U.cover.p U.cover.onto a

#print axioms quotientRead_mk
#print axioms sourceMk_onto
#print axioms frameRead_mk
#print axioms readEval_stable
end NativeFrame
end Fibre.Frame.FrameBridgePC
end HigherReconstruction.D5Contact.Formal.Geometry
end