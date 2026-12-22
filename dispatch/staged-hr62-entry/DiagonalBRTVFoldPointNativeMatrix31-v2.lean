import HigherReconstruction.DiagonalBRTVFoldPointHighSlots31
import HigherReconstruction.DiagonalBRTVPointAmbientKoszul31

/-! The pure coefficient matrix of the actual Fold. The Laurent powers
cancel for both adjacent slots, with the even row's real period -1.
Thus the two coefficients are the original Koszul contraction and
wedge matrices over P, with no extra sign or new selected model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators CompletedDiagonalSpecialization
open DiagonalOrdinary DiagonalExterior DiagonalWeights DiagonalRect DiagonalMixed ExteriorFiniteBasis
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I} (hb : Splits F b)

def pointFoldWholeRead31 (p : ℤ) (x : (point hb).obj.part p) (j : Leg I) : P k I :=
  if hj : 2*((p+len I j)/2)=p+len I j then Fold.read (point hb) p x ⟨j,hj⟩ else 0

theorem pointFoldWholeRead31_packed (p : ℤ) (x : (point hb).obj.part p) (j : Leg I) :
    (exteriorPiBasis (Target k I) I).repr x.val j =
      AddMonoidAlgebra.single ((p+len I j)/2) (pointFoldWholeRead31 hb p x j) := by
  have hw := Fold.weight (point hb) p x j
  change Mono (p+len I j) ((exteriorPiBasis (Target k I) I).repr x.val j) at hw
  by_cases h : 2*((p+len I j)/2)=p+len I j
  · rw [pointFoldWholeRead31, dif_pos h, hw.pack]
    rfl
  · rw [pointFoldWholeRead31, dif_neg h, AddMonoidAlgebra.single_zero]
    exact hw.odd_zero h

private theorem pointFoldCoefficientRead31 (p q r e t : ℤ)
    (hqr : q=p+1+2*r) (het : 2*e=1+t)
    (L : Module.End (Target k I) (Space k I))
    (B : Module.End (P k I) (PointAmbientExterior31 k I))
    (hL : ∀ i j, coeffs L i j = AddMonoidAlgebra.single e (coeffs B i j))
    (hB : ∀ i j, len I i ≠ len I j+t → coeffs B i j = 0)
    (x : (point hb).obj.part p) (i : Fold.Row (point hb) q) :
    (exteriorPiBasis (Target k I) I).repr
      ((AddMonoidAlgebra.single r (1 : P k I) : Target k I) • L x.val)
      i.val ((q+len I i.val)/2) =
      ∑ j : Leg I, pointFoldWholeRead31 hb p x j * coeffs B i.val j := by
  classical
  let E : Space k I →ₗ[Target k I] Target k I := {
    toFun := fun z => (exteriorPiBasis (Target k I) I).repr z i.val
    map_add' := fun z w => congrArg (fun g : Leg I →₀ Target k I => g i.val)
      ((exteriorPiBasis (Target k I) I).repr.map_add z w)
    map_smul' := fun a z => congrArg (fun g : Leg I →₀ Target k I => g i.val)
      (map_smul (exteriorPiBasis (Target k I) I).repr a z) }
  let a : Target k I := AddMonoidAlgebra.single r (1 : P k I)
  let G : Space k I →ₗ[Target k I] Target k I := E.comp (a • L)
  change (G x.val) ((q+len I i.val)/2) = _
  conv_lhs => rw [← (exteriorPiBasis (Target k I) I).sum_repr x.val]
  rw [map_sum G, Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hG : G (exteriorPiBasis (Target k I) I j) = a * coeffs L i.val j := by
    change E (a • L (exteriorPiBasis (Target k I) I j)) = _
    exact map_smul E a (L (exteriorPiBasis (Target k I) I j))
  rw [map_smul G, hG]
  change (((exteriorPiBasis (Target k I) I).repr x.val j) *
      ((AddMonoidAlgebra.single r (1 : P k I) : Target k I) * coeffs L i.val j))
      ((q+len I i.val)/2) = pointFoldWholeRead31 hb p x j * coeffs B i.val j
  rw [pointFoldWholeRead31_packed hb p x j, hL]
  by_cases h : len I i.val = len I j+t
  · have hi := i.property
    change 2*((q+len I i.val)/2)=q+len I i.val at hi
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul]
    rw [AddMonoidAlgebra.single_apply, if_pos (by omega :
      (p+len I j)/2+(r+e)=(q+len I i.val)/2)]
  · rw [hB i.val j h, AddMonoidAlgebra.single_zero, mul_zero, mul_zero,
      Finsupp.zero_apply, mul_zero]

private theorem pointAmbientContractSlot31 (i j : Leg I) (h : len I i ≠ len I j+(-1)) :
    coeffs (contract (rowAll (fun z : I => (X z : P k I)))) i j = 0 := by
  exact pointAmbientContract31_slot k I i j (by omega)

private theorem pointAmbientWedgeSlot31 (i j : Leg I) (h : len I i ≠ len I j+1) :
    coeffs (wedge b) i j = 0 := by
  have hz := pointWedge31_slot b i j h
  rw [pointWedge31_coeff] at hz
  have hzero := congrArg (fun z : Target k I => z 1) hz
  simpa only [AddMonoidAlgebra.single_apply, if_pos rfl, Finsupp.zero_apply] using hzero

def pointFoldPureCoeff31 (b : I → P k I) (i j : Leg I) : P k I :=
  coeffs (contract (rowAll (fun z : I => (X z : P k I)))) i j + coeffs (wedge b) i j

theorem foldPointDOne31_native_matrix (x : (point hb).obj.part (-1)) (i : Fold.Row (point hb) 0) :
    Fold.read (point hb) 0 (Fold.d₁ (point hb) x) i =
      ∑ j : Leg I, pointFoldWholeRead31 hb (-1) x j * pointFoldPureCoeff31 b i.val j := by
  change (exteriorPiBasis (Target k I) I).repr (pointContract31 x.val+pointWedge31 b x.val)
      i.val ((0+len I i.val)/2) = _
  rw [map_add, Finsupp.add_apply, Finsupp.add_apply]
  have hc := pointFoldCoefficientRead31 hb (-1) 0 0 0 (-1) (by decide) (by decide)
    pointContract31 (contract (rowAll (fun z : I => (X z : P k I))))
    pointContract31_coeff pointAmbientContractSlot31 x i
  have ha := pointFoldCoefficientRead31 hb (-1) 0 0 1 1 (by decide) (by decide)
    (pointWedge31 b) (wedge b) (pointWedge31_coeff b)
    (fun i j h => pointAmbientWedgeSlot31 (b:=b) i j h) x i
  change (exteriorPiBasis (Target k I) I).repr ((1 : Target k I) • pointContract31 x.val)
    i.val ((0+len I i.val)/2) = _ at hc
  change (exteriorPiBasis (Target k I) I).repr ((1 : Target k I) • pointWedge31 b x.val)
    i.val ((0+len I i.val)/2) = _ at ha
  rw [one_smul] at hc ha
  rw [hc, ha]
  simp only [pointFoldPureCoeff31, mul_add, Finset.sum_add_distrib]

theorem foldPointDZero31_native_matrix (x : (point hb).obj.part 0) (i : Fold.Row (point hb) (-1)) :
    Fold.read (point hb) (-1) (Fold.d₀ (point hb) x) i =
      ∑ j : Leg I, pointFoldWholeRead31 hb 0 x j * pointFoldPureCoeff31 b i.val j := by
  change (exteriorPiBasis (Target k I) I).repr
      ((AddMonoidAlgebra.single (-1) (1 : P k I) : Target k I) •
        (pointContract31 x.val+pointWedge31 b x.val)) i.val ((-1+len I i.val)/2) = _
  rw [smul_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
  rw [pointFoldCoefficientRead31 hb 0 (-1) (-1) 0 (-1) (by decide) (by decide)
      pointContract31 (contract (rowAll (fun z : I => (X z : P k I))))
      pointContract31_coeff pointAmbientContractSlot31 x i,
    pointFoldCoefficientRead31 hb 0 (-1) (-1) 1 1 (by decide) (by decide)
      (pointWedge31 b) (wedge b) (pointWedge31_coeff b)
      (fun i j h => pointAmbientWedgeSlot31 (b:=b) i j h) x i]
  simp only [pointFoldPureCoeff31, mul_add, Finset.sum_add_distrib]

#print axioms pointFoldWholeRead31_packed
#print axioms foldPointDOne31_native_matrix
#print axioms foldPointDZero31_native_matrix
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
