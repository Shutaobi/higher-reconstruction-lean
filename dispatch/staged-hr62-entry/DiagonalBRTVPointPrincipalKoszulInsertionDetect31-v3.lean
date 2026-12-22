import HigherReconstruction.DiagonalBRTVPointPrincipalKoszulExteriorOne31

/-! The remaining low-exterior Tate check: the splitting vector induces
an injection from the degree-zero residue class to the first pure
Koszul homology. This is proved by a lift to P and F-cancellation on
the actual degree-zero component. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalMixed DiagonalTower KoszulQuotientCycleLift31
universe u
variable (k I : Type u) [Field k] [Fintype I]
variable {F : P k I} (b : I → P k I)

theorem pointPrincipalKoszul31_insertion_detect_zero (hb : Splits F b) (hF : F ≠ 0)
    (t : (pointAmbientKoszul31 k I).X 0)
    (h : ∃ z : (pointPrincipalKoszul31 k I F).X (-2),
      (pointPrincipalKoszul31 k I F).d (-2) z =
        principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) (pointAmbientKoszulInsertion31 k I b t)) :
    ∃ u : (pointAmbientKoszul31 k I).X (-1), (pointAmbientKoszul31 k I).d (-1) u = t := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,rfl⟩ := (principalQuotReduction31 (pointAmbientKoszul31 k I) F).onto (-2) z
  change principalQuotD31 (pointAmbientKoszul31 k I) F (-2)
    (principalQuotMk31 (pointAmbientKoszul31 k I) F (-2) w) =
      principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) (pointAmbientKoszulInsertion31 k I b t) at hz
  rw [principalQuotD31_mk] at hz
  let dw : (pointAmbientKoszul31 k I).X (-1) := (pointAmbientKoszul31 k I).d (-2) w
  have h₀ : principalQuotMk31 (pointAmbientKoszul31 k I) F (-1)
      (pointAmbientKoszulInsertion31 k I b t - dw) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hz.symm
  obtain ⟨u,hu⟩ := (principalQuotMk31_zero_iff (pointAmbientKoszul31 k I) F (-1) _).mp h₀
  have hdd : (pointAmbientKoszul31 k I).d (-1) dw = 0 :=
    (pointAmbientKoszul31 k I).dd (-2) w
  have hc : F • (pointAmbientKoszul31 k I).d (-1) u = F • t := by
    rw [← map_smul, hu, map_sub, pointAmbientKoszulInsertion31_d k I b hb, hdd, sub_zero]
  exact ⟨u, pointKoszulSlab31_F_injective k I F 0 hF hc⟩

theorem pointPrincipalKoszul31_insertion_detect_boundary (hb : Splits F b) (hF : F ≠ 0)
    (t : (pointAmbientKoszul31 k I).X 0)
    (h : ∃ z : (pointPrincipalKoszul31 k I F).X (-2),
      (pointPrincipalKoszul31 k I F).d (-2) z =
        principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) (pointAmbientKoszulInsertion31 k I b t)) :
    ∃ y : (pointPrincipalKoszul31 k I F).X (-1),
      (pointPrincipalKoszul31 k I F).d (-1) y =
        principalQuotMk31 (pointAmbientKoszul31 k I) F 0 t := by
  obtain ⟨u,hu⟩ := pointPrincipalKoszul31_insertion_detect_zero k I b hb hF t h
  refine ⟨principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) u, ?_⟩
  change principalQuotD31 (pointAmbientKoszul31 k I) F (-1)
    (principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) u) = _
  rw [principalQuotD31_mk, hu]
  rfl

#print axioms pointPrincipalKoszul31_insertion_detect_zero
#print axioms pointPrincipalKoszul31_insertion_detect_boundary
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
