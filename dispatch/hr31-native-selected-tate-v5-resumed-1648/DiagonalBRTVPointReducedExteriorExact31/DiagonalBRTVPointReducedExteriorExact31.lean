import HigherReconstruction.DiagonalBRTVPointReducedExteriorOps31
import HigherReconstruction.DiagonalBRTVPointPrincipalKoszulInsertionDetect31

/-! The three exact local cases for the true pure exterior coordinates:
higher exterior degree, exceptional exterior degree one, and detection
of the insertion class at exterior degree zero. Their primitives are
transported through the checked principal-quotient coordinate map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators CompletedDiagonalSpecialization
open DiagonalOrdinary DiagonalExterior DiagonalWeights DiagonalRect DiagonalMixed ExteriorFiniteBasis
open PointRecovery PointRecovery.Morita DiagonalRight DiagonalTower KoszulQuotientCycleLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

private theorem pointKoszulReducedRead31_zero_local (n : ℤ) :
    pointKoszulReducedRead31 s n (0 : pointKoszulSlab31 k I n) = 0 := by
  funext i
  change s.π ((exteriorPiBasis (P k I) I).repr (0 : PointAmbientExterior31 k I) i) = 0
  rw [map_zero, Finsupp.zero_apply, map_zero]

private theorem pointKoszulReducedRead31_add_local (n : ℤ) (x y : pointKoszulSlab31 k I n) :
    pointKoszulReducedRead31 s n (x+y) = pointKoszulReducedRead31 s n x + pointKoszulReducedRead31 s n y := by
  funext i
  change s.π ((exteriorPiBasis (P k I) I).repr (x.val+y.val) i) = _
  rw [map_add, Finsupp.add_apply, map_add]
  rfl

private theorem pointKoszulReducedRead31_same_support (n : ℤ) (x : pointKoszulSlab31 k I n) :
    PointExteriorSupport31 (-n) (pointKoszulReducedRead31 s n x) :=
  fun i h => pointKoszulReducedRead31_supported s n x i (by omega)

theorem pointExteriorC31_exact_high31 (n : ℤ) (hn : n+1 ≤ -2) (hF : F ≠ 0)
    (z : Leg I → R) (hz : PointExteriorSupport31 (-(n+1)) z) (hc : pointExteriorC31 s z = 0) :
    ∃ y : Leg I → R, PointExteriorSupport31 (-n) y ∧ pointExteriorC31 s y = z := by
  obtain ⟨x,hx⟩ := pointKoszulReducedRead31_onto s (n+1) z (fun i h => hz i (by omega))
  have hread : pointKoszulReducedRead31 s (n+1+1) ((pointAmbientKoszul31 k I).d (n+1) x) = 0 := by
    rw [pointKoszulReducedRead31_d, hx]
    exact hc
  have hcycle := (pointKoszulReducedRead31_eq_iff s (n+1+1)
    ((pointAmbientKoszul31 k I).d (n+1) x) 0).mp
    (hread.trans (pointKoszulReducedRead31_zero_local s (n+1+1)).symm)
  rw [map_zero] at hcycle
  have hcx : (pointPrincipalKoszul31 k I F).d (n+1)
      (principalQuotMk31 (pointAmbientKoszul31 k I) F (n+1) x) = 0 :=
    (principalQuotD31_mk (pointAmbientKoszul31 k I) F (n+1) x).trans hcycle
  obtain ⟨q,hq⟩ := pointPrincipalKoszul31_exact_exterior_ge_two k I F n hn hF _ hcx
  obtain ⟨y,rfl⟩ := (principalQuotReduction31 (pointAmbientKoszul31 k I) F).onto n q
  change principalQuotD31 (pointAmbientKoszul31 k I) F n
    (principalQuotMk31 (pointAmbientKoszul31 k I) F n y) =
      principalQuotMk31 (pointAmbientKoszul31 k I) F (n+1) x at hq
  rw [principalQuotD31_mk] at hq
  have hy := (pointKoszulReducedRead31_eq_iff s (n+1) ((pointAmbientKoszul31 k I).d n y) x).mpr hq
  rw [pointKoszulReducedRead31_d] at hy
  exact ⟨_,pointKoszulReducedRead31_same_support s n y,hy.trans hx⟩

variable (b : I → P k I)

private theorem pointKoszulReducedRead31_insert (x : pointKoszulSlab31 k I 0) :
    pointKoszulReducedRead31 s (-1) (pointAmbientKoszulInsertion31 k I b x) =
      pointExteriorA31 s b (pointKoszulReducedRead31 s 0 x) := by
  funext i
  exact pointKoszulReducedMatrix31_read s (wedge b) x.val i

theorem pointExteriorC31_exact_slot_one31 (hb : Splits F b)
    (z : Leg I → R) (hz : PointExteriorSupport31 1 z) (hc : pointExteriorC31 s z = 0) :
    ∃ (y t : Leg I → R), PointExteriorSupport31 2 y ∧ PointExteriorSupport31 0 t ∧
      pointExteriorC31 s y + pointExteriorA31 s b t = z := by
  obtain ⟨x,hx⟩ := pointKoszulReducedRead31_onto s (-1) z (fun i h => hz i (by omega))
  have hread : pointKoszulReducedRead31 s 0 ((pointAmbientKoszul31 k I).d (-1) x) = 0 := by
    have hd := pointKoszulReducedRead31_d s (-1) x
    change pointKoszulReducedRead31 s 0 ((pointAmbientKoszul31 k I).d (-1) x) =
      pointExteriorC31 s (pointKoszulReducedRead31 s (-1) x) at hd
    exact hd.trans ((congrArg (pointExteriorC31 s) hx).trans hc)
  have hcycle := (pointKoszulReducedRead31_eq_iff s 0 ((pointAmbientKoszul31 k I).d (-1) x) 0).mp
    (hread.trans (pointKoszulReducedRead31_zero_local s 0).symm)
  rw [map_zero] at hcycle
  have hcx : (pointPrincipalKoszul31 k I F).d (-1) (principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) x) = 0 :=
    (principalQuotD31_mk (pointAmbientKoszul31 k I) F (-1) x).trans hcycle
  obtain ⟨q,t,hq⟩ := pointPrincipalKoszul31_exterior_one k I b hb _ hcx
  obtain ⟨y,rfl⟩ := (principalQuotReduction31 (pointAmbientKoszul31 k I) F).onto (-2) q
  let dy : pointKoszulSlab31 k I (-1) := (pointAmbientKoszul31 k I).d (-2) y
  let it : pointKoszulSlab31 k I (-1) := pointAmbientKoszulInsertion31 k I b t
  let Q : pointKoszulSlab31 k I (-1) →ₗ[P k I]
      principalQuotient31 (pointAmbientKoszul31 k I) F (-1) :=
    principalQuotMk31 (pointAmbientKoszul31 k I) F (-1)
  let dyQ : principalQuotient31 (pointAmbientKoszul31 k I) F (-1) :=
    principalQuotD31 (pointAmbientKoszul31 k I) F (-2)
      (principalQuotMk31 (pointAmbientKoszul31 k I) F (-2) y)
  change dyQ + Q it = Q x at hq
  have hqD : dyQ = Q dy := principalQuotD31_mk (pointAmbientKoszul31 k I) F (-2) y
  have hsum : Q (dy+it) = Q x := by rw [map_add Q,← hqD,hq]
  have hy := (pointKoszulReducedRead31_eq_iff s (-1) (dy+it) x).mpr hsum
  have hd : pointKoszulReducedRead31 s (-1) dy =
      pointExteriorC31 s (pointKoszulReducedRead31 s (-2) y) :=
    pointKoszulReducedRead31_d s (-2) y
  have hi : pointKoszulReducedRead31 s (-1) it =
      pointExteriorA31 s b (pointKoszulReducedRead31 s 0 t) :=
    pointKoszulReducedRead31_insert s b t
  rw [pointKoszulReducedRead31_add_local, hd, hi] at hy
  exact ⟨_,_,pointKoszulReducedRead31_same_support s (-2) y,
    pointKoszulReducedRead31_same_support s 0 t,hy.trans hx⟩

theorem pointExteriorA31_detect31 (hb : Splits F b) (hF : F ≠ 0)
    (z w : Leg I → R) (hz : PointExteriorSupport31 0 z) (hw : PointExteriorSupport31 2 w)
    (h : pointExteriorC31 s w = pointExteriorA31 s b z) :
    ∃ y : Leg I → R, PointExteriorSupport31 1 y ∧ pointExteriorC31 s y = z := by
  obtain ⟨t,ht⟩ := pointKoszulReducedRead31_onto s 0 z (fun i hi => hz i (by omega))
  obtain ⟨v,hv⟩ := pointKoszulReducedRead31_onto s (-2) w (fun i hi => hw i (by omega))
  have he : pointKoszulReducedRead31 s (-1) ((pointAmbientKoszul31 k I).d (-2) v) =
      pointKoszulReducedRead31 s (-1) (pointAmbientKoszulInsertion31 k I b t) := by
    have hd := pointKoszulReducedRead31_d s (-2) v
    change pointKoszulReducedRead31 s (-1) ((pointAmbientKoszul31 k I).d (-2) v) =
      pointExteriorC31 s (pointKoszulReducedRead31 s (-2) v) at hd
    rw [hd, pointKoszulReducedRead31_insert, hv, ht]
    exact h
  have hq := (pointKoszulReducedRead31_eq_iff s (-1) ((pointAmbientKoszul31 k I).d (-2) v)
    (pointAmbientKoszulInsertion31 k I b t)).mp he
  have he' : ∃ y : (pointPrincipalKoszul31 k I F).X (-2),
      (pointPrincipalKoszul31 k I F).d (-2) y =
        principalQuotMk31 (pointAmbientKoszul31 k I) F (-1) (pointAmbientKoszulInsertion31 k I b t) :=
    ⟨principalQuotMk31 (pointAmbientKoszul31 k I) F (-2) v,
      (principalQuotD31_mk (pointAmbientKoszul31 k I) F (-2) v).trans hq⟩
  obtain ⟨y,hy⟩ := pointPrincipalKoszul31_insertion_detect_zero k I b hb hF t he'
  have hr := (pointKoszulReducedRead31_d s (-1) y).symm
  rw [hy] at hr
  change pointExteriorC31 s (pointKoszulReducedRead31 s (-1) y) = pointKoszulReducedRead31 s 0 t at hr
  rw [ht] at hr
  exact ⟨_,pointKoszulReducedRead31_same_support s (-1) y,hr⟩

#print axioms pointExteriorC31_exact_high31
#print axioms pointExteriorC31_exact_slot_one31
#print axioms pointExteriorA31_detect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
