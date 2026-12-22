import HigherReconstruction.DiagonalBRTVPointPrincipalKoszulPositive31

/-! At exterior degree one, the remaining mod-F cycles are precisely
generated modulo boundaries by the actual Koszul splitting vector.
Its lift is multiplication by wedge b on the native degree-zero part. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators
open CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior DiagonalWeights
open DiagonalMixed ExteriorFiniteBasis DiagonalTower KoszulQuotientCycleLift31
universe u
variable (k I : Type u) [Field k] [Fintype I]
variable {F : P k I} (b : I → P k I)

private theorem pointAmbientWedge31_slot (i j : Leg I) (h : len I i ≠ len I j+1) :
    coeffs (wedge b) i j = 0 := by
  have hz := pointWedge31_slot b i j h
  rw [pointWedge31_coeff] at hz
  have hz₁ := congrArg (fun c : Target k I => c 1) hz
  simpa only [AddMonoidAlgebra.single_apply, if_pos rfl, Finsupp.zero_apply] using hz₁

private theorem pointKoszulSlab31_wedge_mem (n : ℤ) (x : PointAmbientExterior31 k I)
    (hx : x ∈ pointKoszulSlab31 k I n) :
    wedge b x ∈ pointKoszulSlab31 k I (n-1) := by
  classical
  intro i hi
  change (exteriorPiBasis (P k I) I).repr (wedge b x) i = 0
  conv_lhs => rw [← (exteriorPiBasis (P k I) I).sum_repr x]
  rw [map_sum, map_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, map_smul, Finsupp.smul_apply]
  change (exteriorPiBasis (P k I) I).repr x j • coeffs (wedge b) i j = 0
  by_cases hj : len I j+n=0
  · have hs : len I i ≠ len I j+1 := by
      intro e
      exact hi (by omega)
    rw [pointAmbientWedge31_slot k I b i j hs, smul_zero]
  · have hz : (exteriorPiBasis (P k I) I).repr x j = 0 := hx j hj
    rw [hz, zero_smul]

private theorem weight_nonneg31 (n : ℕ) (i : Idx n) : 0 ≤ weight n i := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    change Idx n ⊕ Idx n at i
    rcases i with i | i
    · exact ih i
    · change 0 ≤ weight n i + 1
      have h := ih i
      omega

private theorem pointKoszulSlab31_positive_zero {n : ℤ} (hn : 0<n)
    (x : PointAmbientExterior31 k I) (hx : x ∈ pointKoszulSlab31 k I n) : x = 0 := by
  apply (exteriorPiBasis (P k I) I).repr.injective
  apply Finsupp.ext
  intro i
  rw [map_zero, Finsupp.zero_apply]
  exact hx i (by
    have h : 0 ≤ len I i := weight_nonneg31 (Fintype.card I) i
    omega)

def pointAmbientKoszulInsertion31 :
    (pointAmbientKoszul31 k I).X 0 →ₗ[P k I] (pointAmbientKoszul31 k I).X (-1) :=
  ((wedge b).domRestrict (pointKoszulSlab31 k I 0)).codRestrict _
    (fun x => pointKoszulSlab31_wedge_mem k I b 0 x.val x.property)

theorem pointAmbientKoszulInsertion31_d (hb : Splits F b)
    (t : (pointAmbientKoszul31 k I).X 0) :
    (pointAmbientKoszul31 k I).d (-1) (pointAmbientKoszulInsertion31 k I b t) = F • t := by
  apply Subtype.ext
  change pointAmbientContract31 k I (wedge b t.val) = F • t.val
  have ht : pointAmbientContract31 k I t.val = 0 :=
    pointKoszulSlab31_positive_zero k I (show (0:ℤ)<0+1 by decide)
      (pointAmbientContract31 k I t.val) (pointKoszulSlab31_contract_mem k I 0 t.val t.property)
  have hh := DFunLike.congr_fun (basicCAR (rowAll (fun i : I => (X i : P k I))) b) t.val
  change pointAmbientContract31 k I (wedge b t.val) + wedge b (pointAmbientContract31 k I t.val) =
    scalar (rowAll (fun i : I => (X i : P k I)) b) t.val at hh
  rw [ht, map_zero, add_zero, scalar_apply, rowAll_apply] at hh
  exact hh.trans (congrArg (fun a : P k I => a • t.val) hb)

theorem pointPrincipalKoszul31_exterior_one (hb : Splits F b)
    (x : (pointPrincipalKoszul31 k I F).X (-1)) (hx : (pointPrincipalKoszul31 k I F).d (-1) x = 0) :
    ∃ (y : (pointPrincipalKoszul31 k I F).X (-2)) (t : (pointAmbientKoszul31 k I).X 0),
      (show (pointPrincipalKoszul31 k I F).X (-1) from (pointPrincipalKoszul31 k I F).d (-2) y) +
        (show (pointPrincipalKoszul31 k I F).X (-1) from
          principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) (pointAmbientKoszulInsertion31 k I b t)) = x :=
  exceptional_read (principalQuotReduction31 (pointAmbientKoszul31 k I) F) (-2)
    (pointAmbientKoszul31_exact_away_zero k I (-2) (by decide))
    (pointAmbientKoszulInsertion31 k I b) (pointAmbientKoszulInsertion31_d k I b hb) x hx

#print axioms pointAmbientKoszulInsertion31
#print axioms pointAmbientKoszulInsertion31_d
#print axioms pointPrincipalKoszul31_exterior_one
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
