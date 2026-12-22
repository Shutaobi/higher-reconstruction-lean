import HigherReconstruction.HRMarkedCFOriginalPlaneAffine31

/-! The genuine planar configuration quotient from Kontsevich S1
and §6.6: same finite labels, injective planar configuration,
and actual complex translation / strictly positive scale relation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ}
set_option maxHeartbeats 1450000

def cfOriginalPlaneOrbit31 (P Q : Fibre K r) : Prop :=
  ∃ a : K × K, ∃ s : K, 0<s ∧ ∀ i, Q.val i = cfOriginalPlaneAffine31 a s (P.val i)

theorem cfOriginalPlaneOrbit_refl31 (P : Fibre K r) : cfOriginalPlaneOrbit31 P P :=
  ⟨0,1,zero_lt_one,fun i => (cfOriginalPlaneAffine_id31 (P.val i)).symm⟩

theorem cfOriginalPlaneOrbit_symm31 {P Q : Fibre K r} (h : cfOriginalPlaneOrbit31 P Q) :
    cfOriginalPlaneOrbit31 Q P := by
  obtain ⟨a,s,hs,e⟩ := h
  refine ⟨(-a.1/s,-a.2/s),s⁻¹,inv_pos.mpr hs,fun i => ?_⟩
  rw [← cfOriginalPlaneNormalize_asAffine31 a s (Q.val i),e i,
    cfOriginalPlaneAffine_normalize31 a s (ne_of_gt hs)]

theorem cfOriginalPlaneOrbit_trans31 {P Q R : Fibre K r}
    (h : cfOriginalPlaneOrbit31 P Q) (j : cfOriginalPlaneOrbit31 Q R) : cfOriginalPlaneOrbit31 P R := by
  obtain ⟨a,s,hs,e⟩ := h
  obtain ⟨b,t,ht,f⟩ := j
  refine ⟨cfOriginalPlaneAffine31 b t a,t*s,mul_pos ht hs,fun i => ?_⟩
  rw [f i,e i,cfOriginalPlaneAffine_comp31]

def cfOriginalPlaneOrbitSetoid31 (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : ℕ) :
    Setoid (Fibre K r) where
  r := cfOriginalPlaneOrbit31
  iseqv := ⟨cfOriginalPlaneOrbit_refl31,cfOriginalPlaneOrbit_symm31,cfOriginalPlaneOrbit_trans31⟩

#print axioms cfOriginalPlaneOrbitSetoid31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
