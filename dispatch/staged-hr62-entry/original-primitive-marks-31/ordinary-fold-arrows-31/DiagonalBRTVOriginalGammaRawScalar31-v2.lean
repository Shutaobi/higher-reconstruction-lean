import HigherReconstruction.DiagonalBRTVExactGammaHZeroFunctor31

/-! The actual exact Γ's raw scalar equality and its H⁰ scalar
equality are equivalent. The proof uses the original linear zeroClass
and does not treat the additive ExactImage.map as k-linear. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Periodic (Cat)
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {Y : Cat.World.{u,u+1} k}
variable {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
variable (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem originalGammaHZeroClass31_smul_iff_raw {M N : OriginalCohCat31 R}
    (a : k) (f : M.coh.M →ₗ[R] N.coh.M) :
    (show Y.enhancement.dg.Hom (Γ M.coh.M) (Γ N.coh.M) 0 from
      J.originalGammaHZeroClass31 (M:=M) (N:=N) ((algebraMap k R a) • f)) =
      a • (show Y.enhancement.dg.Hom (Γ M.coh.M) (Γ N.coh.M) 0 from
        J.originalGammaHZeroClass31 (M:=M) (N:=N) f) ↔
    J.map (X:=M.coh.M) (Y:=N.coh.M) ((algebraMap k R a) • f) =
      a • J.map (X:=M.coh.M) (Y:=N.coh.M) f := by
  let L := Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)
  have h₁ : (L (J.originalGammaHZeroClass31 (M:=M) (N:=N) ((algebraMap k R a) • f))).val =
      J.map (X:=M.coh.M) (Y:=N.coh.M) ((algebraMap k R a) • f) :=
    J.originalGammaHZeroClass31_read (M:=M) (N:=N) ((algebraMap k R a) • f)
  let q : Y.enhancement.dg.Hom (Γ M.coh.M) (Γ N.coh.M) 0 :=
    J.originalGammaHZeroClass31 (M:=M) (N:=N) f
  have h₂ : (L (a • q)).val = a • J.map (X:=M.coh.M) (Y:=N.coh.M) f :=
    (congrArg Subtype.val (map_smul L a q)).trans
      (congrArg (fun x => a • x) (J.originalGammaHZeroClass31_read (M:=M) (N:=N) f))
  constructor
  · intro h
    exact h₁.symm.trans ((congrArg (fun x => (L x).val) h).trans h₂)
  · intro h
    apply L.injective
    apply Subtype.ext
    exact (h₁.trans h).trans h₂.symm

theorem originalGammaHZeroClass31_scalarUnit_iff_raw (M : OriginalCohCat31 R) (a : k) :
    J.originalGammaHZeroClass31 (M:=M) (N:=M)
      ((algebraMap k R a) • (LinearMap.id : M.coh.M →ₗ[R] M.coh.M)) =
      a • Y.enhancement.dg.ident (Γ M.coh.M) ↔
    J.map (X:=M.coh.M) (Y:=M.coh.M)
      ((algebraMap k R a) • (LinearMap.id : M.coh.M →ₗ[R] M.coh.M)) =
      a • Y.G.one (Γ M.coh.M) := by
  have hId := J.originalGammaHZeroClass31_id M
  change J.originalGammaHZeroClass31 (M:=M) (N:=M) LinearMap.id =
    Y.enhancement.dg.ident (Γ M.coh.M) at hId
  simpa only [hId,J.identity M.coh.M] using
    J.originalGammaHZeroClass31_smul_iff_raw (M:=M) (N:=M) a LinearMap.id

#print axioms originalGammaHZeroClass31_smul_iff_raw
#print axioms originalGammaHZeroClass31_scalarUnit_iff_raw
end HigherReconstruction.FiniteQuotient.ExactImage
end
