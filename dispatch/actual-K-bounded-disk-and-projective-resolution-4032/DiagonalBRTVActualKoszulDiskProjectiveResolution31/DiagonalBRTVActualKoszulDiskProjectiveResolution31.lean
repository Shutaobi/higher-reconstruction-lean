import HigherReconstruction.DiagonalBRTVActualBoundedKoszulDisk31
import HigherReconstruction.DiagonalBRTVActualKoszulStrictKernel31
import HigherReconstruction.DiagonalBRTVActualKoszulTermwiseSES31
import HigherReconstruction.DiagonalBRTVActualKoszulConeSquare31
import HigherReconstruction.DiagonalTransportTower

/-! Actual finite strictly K-linear projective replacements over the
underlying ambient ring. Induct on the verified uniform termwise free
bound. At each step use the real four-slot disk, its literal strict
kernel, and the genuine strict K mapping cone of that inclusion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
open DiagonalTower (Chain Quasi)
open FiniteQuotient.Recognition.Periodic (Bound)
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4700

private theorem nativeBoundedKoszulResolutionId_quasi31 (A : KoszulBounded31 F) :
    quasi31 F (𝟙 A) := by
  change Quasi (Chain.id A.base.cochain)
  constructor
  · intro n y hy
    refine ⟨y,hy,0,?_⟩
    change y + A.base.cochain.d n 0 = y
    rw [map_zero,add_zero]
  · intro _ _ _ h
    exact h

theorem actualKoszulProjectiveResolutionOfTermBound31 [IsNoetherianRing (P k I)]
    (n : ℕ) (A : KoszulBounded31 F)
    (h : ∀ i : ℤ, Bound (P k I) n (A.base.cochain.X i)) :
    ∃ P : KoszulBounded31 F, NativeBoundedProjective31 P.base ∧
      ∃ u : P ⟶ A, quasi31 F u := by
  induction n generalizing A with
  | zero =>
    have hP : NativeBoundedProjective31 A.base := by
      intro i
      letI : Module.Free (P k I) (A.base.cochain.X i) := h i
      infer_instance
    exact ⟨A,hP,𝟙 A,nativeBoundedKoszulResolutionId_quasi31 A⟩
  | succ n ih =>
    let B := actualBoundedKoszulDisk31 A
    let p : B ⟶ A := actualBoundedKoszulDiskProj31 A
    let K := actualKoszulStrictKernel31 p
    let j : K ⟶ B := actualKoszulStrictKernelIn31 p
    have hp : ∀ i, Function.Surjective (p.val.app i) := actualBoundedKoszulDiskProj_onto31 A
    have hK : ∀ i, Bound (P k I) n (K.base.cochain.X i) :=
      actualKoszulStrictKernel_bound31 p h (actualBoundedKoszulDiskFree31 A) hp
    obtain ⟨Q,hQ,u,hu⟩ := ih K hK
    let v := nativeKoszulConePrecomp31 u j
    have hv : quasi31 F v := nativeKoszulConePrecomp_quasi31 u j hu
    let w : nativeKoszulCone31 j ⟶ A := actualKoszulSESQuotient31 (actualKoszulStrictKernel_SES31 p hp)
    have hw : quasi31 F w := actualKoszulSESQuotient_quasi31 (actualKoszulStrictKernel_SES31 p hp)
    have hB : NativeBoundedProjective31 B.base := actualBoundedKoszulDiskProjective31 A
    have hP : NativeBoundedProjective31 (nativeKoszulCone31 (u ≫ j)).base := by
      intro i
      letI : Module.Projective (P k I) (B.base.cochain.X i) := hB i
      letI : Module.Projective (P k I) (Q.base.cochain.X (i+1)) := hQ (i+1)
      change Module.Projective (P k I) (B.base.cochain.X i × Q.base.cochain.X (i+1))
      infer_instance
    exact ⟨nativeKoszulCone31 (u ≫ j),hP,v ≫ w,Quasi.comp hw hv⟩

#print axioms actualKoszulProjectiveResolutionOfTermBound31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
