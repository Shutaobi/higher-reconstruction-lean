import HigherReconstruction.DiagonalBRTVLiteralShiftOddCoordinates31

/-! On the exact odd reduction in the original signed suspension,
reconstruct from its original basis by R-linear summation. Prove
the left inverse on the actual quotient. This does not use division
by the potential, injectivity of a coordinate map as a hypothesis,
or the earlier two-sided coordinate-bijection proof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
variable {n : ℕ} (b : Module.Basis (Fin n) (P k I) (Q.size.part (P k I) (-1)))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalShiftOddBasisReconstruct31 : (Fin n → R) →ₗ[R] (s.literalShiftFreeCoh31 Q).M := by
  letI : Module R (Factor.literalShiftFree31 Q) := s.descend (Factor.literalShiftFree_killed31 Q)
  let f := (LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ
  refine { toFun := fun x => ∑ i, x i • f (b i), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change (∑ i, (x i + y i) • f (b i)) = _
    simp only [add_smul,Finset.sum_add_distrib]
  · intro c x
    change (∑ i, (c * x i) • f (b i)) = c • ∑ i, x i • f (b i)
    simp only [mul_smul,Finset.smul_sum]

theorem literalShiftOddBasisReconstruct_mk31 (x : Q.size.part (P k I) (-1)) :
    literalShiftOddBasisReconstruct31 s Q b (fun i => s.π (b.repr x i)) =
      ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ x : (s.literalShiftFreeCoh31 Q).M) := by
  letI : Module R (Factor.literalShiftFree31 Q) := s.descend (Factor.literalShiftFree_killed31 Q)
  let f := (LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ
  change (∑ i, s.π (b.repr x i) • (f (b i) : (s.literalShiftFreeCoh31 Q).M)) = f x
  calc
    _ = ∑ i, f ((b.repr x i) • b i) := Finset.sum_congr rfl (fun i _ =>
      (s.descended (Factor.literalShiftFree_killed31 Q) (b.repr x i) (f (b i))).trans
        (map_smul f _ _).symm)
    _ = f (∑ i, (b.repr x i) • b i) := (map_sum f _ _).symm
    _ = f x := congrArg f (b.sum_repr x)

theorem literalShiftOddBasisReconstruct_leftInverse31 :
    Function.LeftInverse (literalShiftOddBasisReconstruct31 s Q b) (literalShiftOddCoordinates31 s Q b) := by
  intro z
  obtain ⟨x,rfl⟩ := (LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ_surjective
    (show Factor.literalShiftFree31 Q from z)
  exact (congrArg (fun w : Fin n → R => literalShiftOddBasisReconstruct31 s Q b w)
    (literalShiftOddCoordinates_mk31 s Q b x)).trans (literalShiftOddBasisReconstruct_mk31 s Q b x)

#print axioms literalShiftOddBasisReconstruct31
#print axioms literalShiftOddBasisReconstruct_mk31
#print axioms literalShiftOddBasisReconstruct_leftInverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
