import HigherReconstruction.DiagonalBRTVPointAmbientKoszul31
import HigherReconstruction.DiagonalBRTVPrincipalQuotientComplex31
import HigherReconstruction.DiagonalBRTVQuotient

/-! The coordinate read of a pure exterior slab after the specified
hypersurface reduction. Its kernel is literally the principal F
submodule, giving an exact comparison with the already defined graded
Koszul quotient, independent of the Tate exactness argument. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators CompletedDiagonalSpecialization
open DiagonalOrdinary DiagonalExterior DiagonalWeights DiagonalRect DiagonalMixed ExteriorFiniteBasis
open PointRecovery PointRecovery.Morita DiagonalRight DiagonalTower KoszulQuotientCycleLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def pointKoszulReducedRead31 (n : ℤ) (x : pointKoszulSlab31 k I n) : Leg I → R :=
  fun i => s.π ((exteriorPiBasis (P k I) I).repr x.val i)

theorem pointKoszulReducedRead31_supported (n : ℤ) (x : pointKoszulSlab31 k I n) (i : Leg I)
    (hi : len I i+n ≠ 0) : pointKoszulReducedRead31 s n x i = 0 := by
  rw [pointKoszulReducedRead31, x.property i hi, map_zero]

theorem pointKoszulReducedRead31_sub (n : ℤ) (x y : pointKoszulSlab31 k I n) :
    pointKoszulReducedRead31 s n (x-y) = pointKoszulReducedRead31 s n x - pointKoszulReducedRead31 s n y := by
  funext i
  change s.π ((exteriorPiBasis (P k I) I).repr (x.val-y.val) i) = _
  rw [map_sub, Finsupp.sub_apply, map_sub]
  rfl

private def pointKoszulSlabOfRows31 (n : ℤ) (c : Leg I → P k I)
    (hc : ∀ i, len I i+n≠0 → c i=0) : pointKoszulSlab31 k I n := by
  classical
  let v : Leg I →₀ P k I := Finsupp.onFinset Finset.univ c (fun i _ => Finset.mem_univ i)
  refine ⟨(exteriorPiBasis (P k I) I).repr.symm v,?_⟩
  intro i hi
  change (exteriorPiBasis (P k I) I).repr ((exteriorPiBasis (P k I) I).repr.symm v) i = 0
  rw [LinearEquiv.apply_symm_apply]
  exact hc i hi

private theorem pointKoszulSlabOfRows31_read (n : ℤ) (c : Leg I → P k I)
    (hc : ∀ i, len I i+n≠0 → c i=0) (i : Leg I) :
    (exteriorPiBasis (P k I) I).repr (pointKoszulSlabOfRows31 n c hc).val i = c i := by
  classical
  unfold pointKoszulSlabOfRows31
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem pointKoszulReducedRead31_onto (n : ℤ) (z : Leg I → R)
    (hz : ∀ i, len I i+n≠0 → z i=0) :
    ∃ x : pointKoszulSlab31 k I n, pointKoszulReducedRead31 s n x = z := by
  let c : Leg I → P k I := fun i => if len I i+n=0 then (s.onto (z i)).choose else 0
  have hc : ∀ i : Leg I, len I i+n≠0 → c i=0 := by
    intro i hi
    exact if_neg hi
  refine ⟨pointKoszulSlabOfRows31 n c hc,funext fun i => ?_⟩
  change s.π ((exteriorPiBasis (P k I) I).repr (pointKoszulSlabOfRows31 n c hc).val i) = z i
  rw [pointKoszulSlabOfRows31_read n c hc i]
  by_cases hi : len I i+n=0
  · rw [show c i=(s.onto (z i)).choose from if_pos hi]
    exact (s.onto (z i)).choose_spec
  · rw [hc i hi, map_zero, hz i hi]

theorem pointKoszulReducedRead31_ker (n : ℤ) (x : pointKoszulSlab31 k I n) :
    pointKoszulReducedRead31 s n x = 0 ↔ ∃ a : pointKoszulSlab31 k I n, F • a = x := by
  constructor
  · intro hx
    have hh : ∀ i : Leg I, ∃ a : P k I, (exteriorPiBasis (P k I) I).repr x.val i = F*a := by
      intro i
      exact Ideal.mem_span_singleton.mp ((s.eq_zero _).mp (congrFun hx i))
    let c : Leg I → P k I := fun i => if len I i+n=0 then (hh i).choose else 0
    have hc : ∀ i : Leg I, len I i+n≠0 → c i=0 := fun _ hi => if_neg hi
    refine ⟨pointKoszulSlabOfRows31 n c hc, Subtype.ext ?_⟩
    apply (exteriorPiBasis (P k I) I).repr.injective
    apply Finsupp.ext
    intro i
    change (exteriorPiBasis (P k I) I).repr (F • (pointKoszulSlabOfRows31 n c hc).val) i = _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pointKoszulSlabOfRows31_read n c hc i]
    by_cases hi : len I i+n=0
    · rw [show c i=(hh i).choose from if_pos hi]
      exact (hh i).choose_spec.symm
    · rw [hc i hi, mul_zero, x.property i hi]
  · rintro ⟨a,rfl⟩
    funext i
    change s.π ((exteriorPiBasis (P k I) I).repr (F • a.val) i) = 0
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, s.kill, zero_mul]

theorem pointKoszulReducedRead31_eq_iff (n : ℤ) (x y : pointKoszulSlab31 k I n) :
    pointKoszulReducedRead31 s n x = pointKoszulReducedRead31 s n y ↔
      principalQuotMk31 (pointAmbientKoszul31 k I) F n x =
        principalQuotMk31 (pointAmbientKoszul31 k I) F n y := by
  let Q : pointKoszulSlab31 k I n →ₗ[P k I]
    principalQuotient31 (pointAmbientKoszul31 k I) F n :=
    principalQuotMk31 (pointAmbientKoszul31 k I) F n
  change pointKoszulReducedRead31 s n x = pointKoszulReducedRead31 s n y ↔ Q x = Q y
  have hq : Q (x-y) = 0 ↔ ∃ a : pointKoszulSlab31 k I n, F • a = x-y :=
    principalQuotMk31_zero_iff (pointAmbientKoszul31 k I) F n (x-y)
  calc
    _ ↔ pointKoszulReducedRead31 s n (x-y) = 0 := by rw [pointKoszulReducedRead31_sub, sub_eq_zero]
    _ ↔ ∃ a : pointKoszulSlab31 k I n, F • a = x-y := pointKoszulReducedRead31_ker s n (x-y)
    _ ↔ Q (x-y) = 0 := hq.symm
    _ ↔ Q x = Q y := by rw [map_sub, sub_eq_zero]

def pointKoszulReducedMatrix31 (L : Module.End (P k I) (PointAmbientExterior31 k I))
    (z : Leg I → R) (i : Leg I) : R :=
  ∑ j : Leg I, z j * s.π (coeffs L i j)

theorem pointKoszulReducedMatrix31_read
    (L : Module.End (P k I) (PointAmbientExterior31 k I))
    (x : PointAmbientExterior31 k I) (i : Leg I) :
    s.π ((exteriorPiBasis (P k I) I).repr (L x) i) =
      pointKoszulReducedMatrix31 s L (fun j => s.π ((exteriorPiBasis (P k I) I).repr x j)) i := by
  classical
  conv_lhs => rw [← (exteriorPiBasis (P k I) I).sum_repr x]
  rw [map_sum, map_sum, Finsupp.finset_sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]

theorem pointKoszulReducedRead31_d (n : ℤ) (x : pointKoszulSlab31 k I n) :
    pointKoszulReducedRead31 s (n+1) ((pointAmbientKoszul31 k I).d n x) =
      pointKoszulReducedMatrix31 s (pointAmbientContract31 k I) (pointKoszulReducedRead31 s n x) := by
  funext i
  exact pointKoszulReducedMatrix31_read s (pointAmbientContract31 k I) x.val i

#print axioms pointKoszulReducedRead31_supported
#print axioms pointKoszulReducedRead31_onto
#print axioms pointKoszulReducedRead31_ker
#print axioms pointKoszulReducedRead31_eq_iff
#print axioms pointKoszulReducedMatrix31_read
#print axioms pointKoszulReducedRead31_d
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
