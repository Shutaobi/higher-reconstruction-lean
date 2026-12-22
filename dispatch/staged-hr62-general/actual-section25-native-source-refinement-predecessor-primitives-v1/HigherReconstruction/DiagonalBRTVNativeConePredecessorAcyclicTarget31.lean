import HigherReconstruction.DiagonalBRTVNativeConePredecessorInputInv31

/-! If the actual raw target is acyclic, the literal cone predecessor is
a source quasi. This is checked on actual cycle and boundary slots. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeConePred_quasi_of_acyclicTarget31 {A B : BoundedCoh R}
    (f : A ⟶ B) (hB : Acyclic B.cochain) :
    (quasiIso R) (actualNativeChainConePredecessorProjection31 f) := by
  let D := chainCone31 f
  let F : Chain A.cochain B.cochain := f
  change Quasi (show Chain (nativeShift31 D (-1)).cochain A.cochain from
    actualNativeChainConePredecessorProjection31 f)
  constructor
  · intro i a ha
    have hFa : B.cochain.d (i+1) (F.app (i+1) a) = 0 := by
      rw [F.comm,ha,map_zero]
    obtain ⟨b,hb⟩ := hB i (F.app (i+1) a) hFa
    have hD : D.cochain.d i (-b,a) = 0 := by
      apply Prod.ext
      · change B.cochain.d i (-b) + F.app (i+1) a = 0
        rw [map_neg,hb,neg_add_cancel]
      · change -A.cochain.d (i+1) a = 0
        rw [ha,neg_zero]
    refine ⟨actualNativeConePredShiftInput31 D i (-b,a), ?_, 0, ?_⟩
    · exact (actualNativeConePredShiftInput_cycle31 D i (-b,a)).mpr hD
    · rw [actualNativeConePredShiftInput_projection31 f i (-b) a,map_zero,add_zero]
  · rintro i x hx ⟨a₀,ha₀⟩
    obtain ⟨j,hj⟩ : ∃ j : ℤ, j+1 = i := ⟨i-1, by omega⟩
    subst i
    let z : B.cochain.X (j+1) × A.cochain.X (j+1+1) :=
      actualNativeConePredShiftInputInv31 D (j+1) x
    have hz : actualNativeConePredShiftInput31 D (j+1) (z.1,z.2) = x :=
      actualNativeConePredShiftInput_apply_inv31 D (j+1) x
    have hD : D.cochain.d (j+1) (z.1,z.2) = 0 :=
      (actualNativeConePredShiftInput_cycle31 D (j+1) (z.1,z.2)).mp (by rw [hz]; exact hx)
    have ha : A.cochain.d (j+1) a₀ = z.2 := by
      rw [← hz, actualNativeConePredShiftInput_projection31 f (j+1) z.1 z.2] at ha₀
      exact ha₀
    have hb : B.cochain.d (j+1) z.1 + F.app (j+1+1) z.2 = 0 := by
      exact congrArg
        (fun y : B.cochain.X (j+1+1) × A.cochain.X (j+1+1+1) => y.1) hD
    have hCycle : B.cochain.d (j+1) (-z.1 - F.app (j+1) a₀) = 0 := by
      rw [map_sub,map_neg,F.comm,ha]
      calc
        _ = -(B.cochain.d (j+1) z.1 + F.app (j+1+1) z.2) := by abel
        _ = 0 := by rw [hb,neg_zero]
    obtain ⟨b₀,hb₀⟩ := hB j (-z.1 - F.app (j+1) a₀) hCycle
    have hLift : D.cochain.d j (b₀,a₀) = (-(z.1,z.2) : D.cochain.X (j+1)) := by
      apply Prod.ext
      · change B.cochain.d j b₀ + F.app (j+1) a₀ = -z.1
        rw [hb₀,sub_add_cancel]
      · change -A.cochain.d (j+1) a₀ = -z.2
        rw [ha]
    refine ⟨actualNativeConePredShiftInput31 D j (b₀,a₀),?_⟩
    rw [actualNativeConePredShiftInput_d31,hLift,map_neg,neg_neg,hz]

#print axioms actualNativeConePred_quasi_of_acyclicTarget31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
