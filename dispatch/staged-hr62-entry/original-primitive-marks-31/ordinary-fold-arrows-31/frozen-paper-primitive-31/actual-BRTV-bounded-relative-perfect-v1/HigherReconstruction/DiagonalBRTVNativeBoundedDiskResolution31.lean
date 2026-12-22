import HigherReconstruction.DiagonalBRTVNativeBoundedDiskKernel31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeHomotopySquare31
import HigherReconstruction.DiagonalTransportTower

/-! Resolve the very original bounded coherent complex, not just its
individual terms or stalks. Induct on the uniform free-syzygy bound
using the actual disk cover and termwise kernel. The augmentation
through the strict cone square is an actual quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Quasi)
open FiniteQuotient.Recognition.Periodic (Bound)
universe u
variable {S : Type u} [CommRing S]

private theorem nativeDiskResolutionId_quasi31 (A : BoundedCoh S) :
    (quasiIso S) (𝟙 A) := by
  change Quasi (Chain.id A.cochain)
  constructor
  · intro n y hy
    refine ⟨y,hy,0,?_⟩
    change y + A.cochain.d n 0 = y
    rw [map_zero,add_zero]
  · intro _ _ _ h
    exact h

theorem nativeBoundedProjectiveResolutionOfTermBound31 [IsNoetherianRing S]
    (n : ℕ) (A : BoundedCoh S) (h : ∀ i : ℤ, Bound S n (A.cochain.X i)) :
    ∃ Q : BoundedCoh S, NativeBoundedProjective31 Q ∧
      ∃ f : Q ⟶ A, (quasiIso S) f := by
  induction n generalizing A with
  | zero =>
    have hA : NativeBoundedProjective31 A := by
      intro i
      letI : Module.Free S (A.cochain.X i) := h i
      infer_instance
    exact ⟨A,hA,𝟙 A,nativeDiskResolutionId_quasi31 A⟩
  | succ n ih =>
    let E := nativeBoundedDisk31 A
    let K := nativeBoundedDiskKernel31 A
    let j : K ⟶ E := nativeBoundedDiskKernelIn31 A
    obtain ⟨P,hP,f,hf⟩ := ih K (nativeBoundedDiskKernel_bound31 A h)
    let g : P ⟶ E := f ≫ j
    let u : ∀ i, P.cochain.X (i+1) →ₗ[S] E.cochain.X i := fun _ => 0
    have hu (i : ℤ) (x : P.cochain.X (i+1)) :
        (𝟙 E : E ⟶ E).app (i+1) (g.app (i+1) x) - j.app (i+1) (f.app (i+1) x) =
          E.cochain.d i (u i x) + u (i+1) (P.cochain.d (i+1) x) := by
      change j.app (i+1) (f.app (i+1) x) - j.app (i+1) (f.app (i+1) x) =
        E.cochain.d i ((0 : P.cochain.X (i+1) →ₗ[S] E.cochain.X i) x) +
          (0 : P.cochain.X (i+1+1) →ₗ[S] E.cochain.X (i+1)) (P.cochain.d (i+1) x)
      simp only [sub_self,LinearMap.zero_apply,map_zero,add_zero]
    let v := nativeChainConeSquare31 g j f (𝟙 E) u hu
    have hv : (quasiIso S) v :=
      nativeChainConeSquare_quasi31 g j f (𝟙 E) u hu hf (nativeDiskResolutionId_quasi31 E)
    let w : chainCone31 j ⟶ A := nativeTermwiseSESConeAug31 (nativeBoundedDiskTermwiseSES31 A)
    have hw : (quasiIso S) w :=
      nativeTermwiseSESConeAug_quasi31 (nativeBoundedDiskTermwiseSES31 A)
    have hE : NativeBoundedProjective31 E := nativeBoundedDisk_projective31 A
    have hP' : NativeBoundedProjective31 (chainCone31 g) := by
      intro i
      letI : Module.Projective S (E.cochain.X i) := hE i
      letI : Module.Projective S (P.cochain.X (i+1)) := hP (i+1)
      change Module.Projective S (E.cochain.X i × P.cochain.X (i+1))
      infer_instance
    exact ⟨chainCone31 g,hP',v ≫ w,Quasi.comp hw hv⟩

#print axioms nativeBoundedProjectiveResolutionOfTermBound31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
