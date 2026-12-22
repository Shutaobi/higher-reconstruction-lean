import HigherReconstruction.HRMarkedCFOriginalPlaneOrbit31

/-! The exact centred, unit-radius global representative of the
positive-affine planar quotient. The normalizing pair is arbitrary:
Kontsevich §6.6 takes the endpoints of the first edge. Rotation is not
removed. Real positive square-root existence is a separate analytic
specialization, not a theorem about general ordered coefficient fields. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {r : ℕ}
set_option maxHeartbeats 1540000

abbrev CFOriginalPlaneUnitSlice31 (K : Type z) [Field K] {r : ℕ} (u v : Fin r) :=
  {P : Fibre K r // P.val u = 0 ∧ radius (P.val v) = 1}

def cfOriginalPlaneNormalizedFibre31 (P : Fibre K r) (u : Fin r) (s : K) (hs : s ≠ 0) : Fibre K r :=
  ⟨fun i => cfOriginalPlaneNormalize31 (P.val u) s (P.val i),by
    intro i j h
    apply P.property
    have hh := congrArg (cfOriginalPlaneAffine31 (P.val u) s) h
    simpa only [cfOriginalPlaneAffine_restore31 _ _ hs] using hh⟩

theorem cfOriginalPlaneNormalizedFibre_center31 (P : Fibre K r) (u : Fin r) (s : K) (hs : s ≠ 0) :
    (cfOriginalPlaneNormalizedFibre31 P u s hs).val u = 0 := by
  change cfOriginalPlaneNormalize31 (P.val u) s (P.val u) = 0
  simp [cfOriginalPlaneNormalize31]

theorem cfOriginalPlaneNormalizedFibre_radius31 (P : Fibre K r) (u v : Fin r)
    (s : K) (hs : s ≠ 0) (h : radius (P.val v - P.val u) = s^2) :
    radius ((cfOriginalPlaneNormalizedFibre31 P u s hs).val v) = 1 := by
  let N := cfOriginalPlaneNormalizedFibre31 P u s hs
  have hp (i : Fin r) : cfOriginalPlaneAffine31 (P.val u) s (N.val i) = P.val i :=
    cfOriginalPlaneAffine_restore31 (P.val u) s hs (P.val i)
  have eq : s^2 * radius (N.val v) = s^2 * 1 := by
    calc
      s^2 * radius (N.val v) =
        radius (cfOriginalPlaneAffine31 (P.val u) s (N.val v) -
          cfOriginalPlaneAffine31 (P.val u) s (N.val u)) := by
        rw [cfOriginalPlaneAffine_radiusDiff31,
          cfOriginalPlaneNormalizedFibre_center31 P u s hs,sub_zero]
      _ = s^2 := by rw [hp v,hp u,h]
      _ = s^2 * 1 := (mul_one _).symm
  exact mul_left_cancel₀ (pow_ne_zero 2 hs) eq

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem cfOriginalPlaneUnitSlice_unique31 (u v : Fin r) (P Q : CFOriginalPlaneUnitSlice31 K u v)
    (h : cfOriginalPlaneOrbit31 P.val Q.val) : P = Q := by
  obtain ⟨a,s,hs,e⟩ := h
  have a0 : a = 0 := by
    calc
      a = cfOriginalPlaneAffine31 a s 0 := (cfOriginalPlaneAffine_zero31 a s).symm
      _ = cfOriginalPlaneAffine31 a s (P.val.val u) :=
        congrArg (cfOriginalPlaneAffine31 a s) P.property.1.symm
      _ = Q.val.val u := (e u).symm
      _ = 0 := Q.property.1
  have hs2 : s^2 = 1 := by
    have hrad := cfOriginalPlaneAffine_radiusDiff31 a s (P.val.val u) (P.val.val v)
    rw [← e u,← e v] at hrad
    simpa only [P.property.1,Q.property.1,sub_zero,P.property.2,Q.property.2,mul_one]
      using hrad.symm
  have hs1 : s = 1 := by
    have hh : (s-1)*(s+1) = 0 := by
      calc
        (s-1)*(s+1) = s^2-1 := by ring
        _ = 0 := by rw [hs2,sub_self]
    exact sub_eq_zero.mp (mul_eq_zero.mp hh |>.resolve_right (ne_of_gt (add_pos hs zero_lt_one)))
  apply Subtype.ext
  apply Subtype.ext
  funext i
  simpa only [a0,hs1,cfOriginalPlaneAffine_id31] using (e i).symm

def cfOriginalPlaneUnitToQuotient31 (u v : Fin r) (P : CFOriginalPlaneUnitSlice31 K u v) :
    Quotient (cfOriginalPlaneOrbitSetoid31 K r) :=
  Quotient.mk _ P.val

theorem cfOriginalPlaneUnitToQuotient_bijective31 (u v : Fin r)
    (hroot : ∀ P : Fibre K r, ∃ s : K, 0<s ∧ radius (P.val v-P.val u) = s^2) :
    Function.Bijective (cfOriginalPlaneUnitToQuotient31 (K:=K) u v) := by
  constructor
  · intro P Q h
    exact cfOriginalPlaneUnitSlice_unique31 u v P Q (Quotient.exact h)
  · intro q
    refine Quotient.inductionOn q ?_
    intro P
    obtain ⟨s,hs,hsq⟩ := hroot P
    let hne := ne_of_gt hs
    let Y : CFOriginalPlaneUnitSlice31 K u v :=
      ⟨cfOriginalPlaneNormalizedFibre31 P u s hne,
        cfOriginalPlaneNormalizedFibre_center31 P u s hne,
        cfOriginalPlaneNormalizedFibre_radius31 P u v s hne hsq⟩
    refine ⟨Y,Quotient.sound ?_⟩
    exact ⟨P.val u,s,hs,fun i => (cfOriginalPlaneAffine_restore31 (P.val u) s hne (P.val i)).symm⟩

def cfOriginalPlaneUnitQuotientEquiv31 (u v : Fin r)
    (hroot : ∀ P : Fibre K r, ∃ s : K, 0<s ∧ radius (P.val v-P.val u) = s^2) :
    CFOriginalPlaneUnitSlice31 K u v ≃ Quotient (cfOriginalPlaneOrbitSetoid31 K r) :=
  Equiv.ofBijective _ (cfOriginalPlaneUnitToQuotient_bijective31 u v hroot)

#print axioms cfOriginalPlaneNormalizedFibre_center31
#print axioms cfOriginalPlaneNormalizedFibre_radius31
#print axioms cfOriginalPlaneUnitSlice_unique31
#print axioms cfOriginalPlaneUnitToQuotient_bijective31
#print axioms cfOriginalPlaneUnitQuotientEquiv31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
