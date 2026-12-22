import HigherReconstruction.PaperJoins.Sec051NativeFullOriginalIWCore
import HigherReconstruction.JXCite
import HigherReconstruction.PeifferARMap

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open ResidueDual Odd IsLocalRing
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [IsScalarTower K S M] [IsScalarTower K S R]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)
    {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D]
    [Algebra (O K) D] [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B)
    (Q : Parameter K B D) [IsLocalRing R] (l : CechSupport.Lift φ Q)
    (f : U.FourThree) (ar : U.AR φ Q)
    [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))
    {H : Matlis.Hull.Witness K R} (s : l.Stacks H)

def originalReducedMark : U.ReducedDual φ Q := U.reducedDual φ Q l.t l.mem l.marked

/-- Apply the existing IW/Matlis comparison to the actual stable Hom of this
very frame by identity, not a folded representative and not an assumed omega. -/
def originalStableDuality :
    Chart.Duality Q (supportChart φ Q res) (U.stableActions ((U.even K).transport φ)) := by
  letI : IsScalarTower K (supportChart φ Q res).T (StableHom R M U.syz) :=
    (inferInstance : IsScalarTower K R (StableHom R M U.syz))
  let d := CechSupport.Lift.applyCitation (H:=H) (l:=l) s
  let J := (d.completed res).localInput
  let I := U.byCitations φ Q res f (originalReducedMark U φ Q l) ar J
  exact I.duality _ (LinearEquiv.refl K (StableHom R M U.syz)) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The comparison lands in the project's native Omega, including C.cech and
Omega.unwrap, both already present in Chart.Duality.omega. -/
def originalExtOmega : ExtTarget φ Q ≃ₗ[K] Omega K D :=
  (U.iwEquiv φ Q f (ar (originalReducedMark U φ Q l))).symm.trans
    (originalStableDuality U φ Q l f ar res s).omega

theorem originalExtOmega_iw (z : StableHom R M U.syz) :
    originalExtOmega U φ Q l f ar res s (U.iwEquiv φ Q f (ar (originalReducedMark U φ Q l)) z) =
      (originalStableDuality U φ Q l f ar res s).omega z :=
  congrArg (originalStableDuality U φ Q l f ar res s).omega
    ((U.iwEquiv φ Q f (ar (originalReducedMark U φ Q l))).symm_apply_apply z)

theorem originalExtOmega_left (a : B) (v : ExtTarget φ Q) :
    letI := reducedScalars φ Q
    originalExtOmega U φ Q l f ar res s (ExtTwo.Free.inducedBy R D (LinearMap.mulRight R (Q.q a)) v) =
      Omega.left (Q.q a) (originalExtOmega U φ Q l f ar res s v) := by
  letI := reducedScalars φ Q
  let i := ar (originalReducedMark U φ Q l)
  let e := U.iwEquiv φ Q f i
  let Y := U.stableActions ((U.even K).transport φ)
  obtain ⟨z,rfl⟩ := e.surjective v
  have h₁ : e (Y.left a z) = ExtTwo.Free.inducedBy R D (LinearMap.mulRight R (Q.q a)) (e z) :=
    U.iw_post φ Q i _ _
  calc
    _ = originalExtOmega U φ Q l f ar res s (e (Y.left a z)) :=
      congrArg (originalExtOmega U φ Q l f ar res s) h₁.symm
    _ = (originalStableDuality U φ Q l f ar res s).omega (Y.left a z) :=
      originalExtOmega_iw U φ Q l f ar res s _
    _ = Omega.left (Q.q a) ((originalStableDuality U φ Q l f ar res s).omega z) :=
      (originalStableDuality U φ Q l f ar res s).left _ _
    _ = _ := congrArg (Omega.left (Q.q a)) (originalExtOmega_iw U φ Q l f ar res s z).symm

theorem originalExtOmega_right (b : B) (v : ExtTarget φ Q) :
    letI := reducedScalars φ Q
    originalExtOmega U φ Q l f ar res s (ExtTwo.Free.inducedBy R D (LinearMap.mulLeft R (Q.q b)) v) =
      Omega.right (Q.q b) (originalExtOmega U φ Q l f ar res s v) := by
  letI := reducedScalars φ Q
  let i := ar (originalReducedMark U φ Q l)
  let e := U.iwEquiv φ Q f i
  let Y := U.stableActions ((U.even K).transport φ)
  obtain ⟨z,rfl⟩ := e.surjective v
  have h₁ : e (Y.right z b) = ExtTwo.Free.inducedBy R D (LinearMap.mulLeft R (Q.q b)) (e z) :=
    U.iw_pre φ Q i _ _
  calc
    _ = originalExtOmega U φ Q l f ar res s (e (Y.right z b)) :=
      congrArg (originalExtOmega U φ Q l f ar res s) h₁.symm
    _ = (originalStableDuality U φ Q l f ar res s).omega (Y.right z b) :=
      originalExtOmega_iw U φ Q l f ar res s _
    _ = Omega.right (Q.q b) ((originalStableDuality U φ Q l f ar res s).omega z) :=
      (originalStableDuality U φ Q l f ar res s).right _ _
    _ = _ := congrArg (Omega.right (Q.q b)) (originalExtOmega_iw U φ Q l f ar res s z).symm

/-- Directly observe that the native Omega and the marked local-duality
isomorphism use the same hull, the same completed class and the same fraction. -/
theorem originalExtOmega_fraction (v : ExtTarget φ Q) (n : ℕ) (x : D) :
    letI := reducedScalars φ Q
    Omega.unwrap (originalExtOmega U φ Q l f ar res s v)
        ((supportChart φ Q res).cech (Parameter.slot (k:=K) n x)) =
      H.seed.ell ((CechSupport.Lift.applyCitation (H:=H) (l:=l) s).duality
        (AdicCompletion.of (maximalIdeal R) (ExtTarget φ Q) v) (CechSupport.Loc.layer l.t D n x)) := by
  letI := reducedScalars φ Q
  let d := CechSupport.Lift.applyCitation (H:=H) (l:=l) s
  let e := U.iwEquiv φ Q f (ar (originalReducedMark U φ Q l))
  obtain ⟨z,rfl⟩ := e.surjective v
  rw [originalExtOmega_iw]
  have hc := (originalStableDuality U φ Q l f ar res s).evaluate z (Parameter.slot (k:=K) n x)
  have h₁ := congrArg H.seed.ell (d.fraction res (e z) n x)
  exact hc.trans h₁

#print axioms originalExtOmega_left
#print axioms originalExtOmega_right
#print axioms originalExtOmega_fraction
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
