import HigherReconstruction.DiagonalBRTVNativeBoundedKProjective31
import HigherReconstruction.DiagonalBRTVNativeKbQuasiPostCancel31
import HigherReconstruction.DiagonalBRTVCWActualRowHomAcyclic31

/-! A map from a bounded projective complex lifts through the original
native quasi-isomorphism up to the original chain homotopy. This uses
the two literal components of the null-homotopy into the real cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
open DiagonalTower (Chain)
open NativeHomotopy (NativeHomotopic)
open SYStalk.CWArityRows31 (cwFromSuccessor31 cwFromSuccessor_apply31)
universe u
variable {R : Type u} [CommRing R] {P A B : BoundedCoh R}

private def nativeProjectiveLiftComponent31 (s : A ⟶ B)
    (H : ∀ i, P.cochain.X (i+1) →ₗ[R] (chainCone31 s).cochain.X i) (i : ℤ) :
    P.cochain.X i →ₗ[R] A.cochain.X i :=
  cwFromSuccessor31 (Z:=fun j => P.cochain.X j →ₗ[R] A.cochain.X j)
    (fun j => (LinearMap.snd R (B.cochain.X j) (A.cochain.X (j+1))).comp (H j)) i

private theorem nativeProjectiveLiftComponent_apply31 (s : A ⟶ B)
    (H : ∀ i, P.cochain.X (i+1) →ₗ[R] (chainCone31 s).cochain.X i) (i : ℤ) (x : P.cochain.X (i+1)) :
    nativeProjectiveLiftComponent31 s H (i+1) x = (H i x).2 := by
  unfold nativeProjectiveLiftComponent31
  rw [cwFromSuccessor_apply31]
  rfl

theorem nativeProjective_lift_quasi31 (hP : NativeBoundedProjective31 P)
    (s : A ⟶ B) (hs : (quasiIso R) s) (f : P ⟶ B) :
    ∃ g : P ⟶ A, NativeHomotopic (A:=P) (B:=B) f (g ≫ s) := by
  let j := f ≫ chainConeTargetIn31 s
  obtain ⟨H,hH⟩ := nativeChain_nullHomotopy_from_projective31 j hP ((chainCone31_acyclic_iff s).2 hs)
  let g : P ⟶ A := (show Chain P.cochain A.cochain from {
    app := nativeProjectiveLiftComponent31 s H
    comm i x := by
      obtain ⟨n,rfl⟩ : ∃ n : ℤ, i=n+1 := ⟨i-1,by omega⟩
      simp only [nativeProjectiveLiftComponent_apply31]
      have hh := congrArg Prod.snd (hH n x)
      change 0 = -(A.cochain.d (n+1) (H n x).2) +
        (H (n+1) (P.cochain.d (n+1) x)).2 at hh
      have hh' : (H (n+1) (P.cochain.d (n+1) x)).2 - A.cochain.d (n+1) (H n x).2 = 0 := by
        simpa only [sub_eq_add_neg,add_comm] using hh.symm
      exact (sub_eq_zero.mp hh').symm })
  refine ⟨g,⟨fun i => (LinearMap.fst R (B.cochain.X i) (A.cochain.X (i+1))).comp (H i),?_⟩⟩
  intro i x
  have h := congrArg Prod.fst (hH i x)
  change f.app (i+1) x = B.cochain.d i (H i x).1 + s.app (i+1) (H i x).2 +
    (H (i+1) (P.cochain.d (i+1) x)).1 at h
  change f.app (i+1) x - s.app (i+1) (nativeProjectiveLiftComponent31 s H (i+1) x) =
    B.cochain.d i (H i x).1 + (H (i+1) (P.cochain.d (i+1) x)).1
  rw [nativeProjectiveLiftComponent_apply31,h]
  abel

#print axioms nativeProjective_lift_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
