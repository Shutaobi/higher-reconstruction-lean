import HigherReconstruction.DiagonalBRTVLiteralShiftOddCoordinates31

/-! The actual retained original odd parity, modulo the actual F
action, is finite free over the genuine R. The inverse is justified
by the exact fibre ideal, coordinate for coordinate. -/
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

theorem literalShiftOddCoordinates_surjective31 : Function.Surjective (literalShiftOddCoordinates31 s Q b) := by
  intro z
  let q : Fin n → P k I := fun i => (s.onto (z i)).choose
  let v := b.equivFun.symm q
  refine ⟨(LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ v,?_⟩
  rw [literalShiftOddCoordinates_mk31]
  funext i
  have he : b.repr v i=q i := congrFun (b.equivFun.apply_symm_apply q) i
  rw [he]
  exact (s.onto (z i)).choose_spec

private theorem literalShiftOddCoordinates_zero31 (x : (s.literalShiftFreeCoh31 Q).M)
    (hx : literalShiftOddCoordinates31 s Q b x=0) : x=0 := by
  obtain ⟨v,rfl⟩ := (LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ_surjective
    (show Factor.literalShiftFree31 Q from x)
  have hz : (fun i => s.π (b.repr v i))=(0 : Fin n → R) :=
    (literalShiftOddCoordinates_mk31 s Q b v).symm.trans hx
  have hr (i : Fin n) : b.repr v i ∈ Ideal.span {F} := (s.eq_zero _).mp (congrFun hz i)
  choose q hq using fun i => Ideal.mem_span_singleton.mp (hr i)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨b.equivFun.symm q,?_⟩
  apply b.equivFun.injective
  funext i
  change b.repr (F • b.equivFun.symm q) i=b.repr v i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  rw [show b.repr (b.equivFun.symm q) i=q i from congrFun (b.equivFun.apply_symm_apply q) i]
  first
  | exact (hq i).symm
  | exact hq i
  | simpa only [mul_comm] using (hq i).symm
  | simpa only [mul_comm] using hq i

theorem literalShiftOddCoordinates_injective31 : Function.Injective (literalShiftOddCoordinates31 s Q b) := by
  intro x y h
  apply sub_eq_zero.mp
  apply literalShiftOddCoordinates_zero31 s Q b
  rw [map_sub,h,sub_self]

def literalShiftOddFreeEquiv31 :
    (s.literalShiftFreeCoh31 Q).M ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.ofBijective (literalShiftOddCoordinates31 s Q b)
    ⟨literalShiftOddCoordinates_injective31 s Q b,literalShiftOddCoordinates_surjective31 s Q b⟩

theorem literalShiftFreeCoh_free31 : Module.Free R (s.literalShiftFreeCoh31 Q).M := by
  classical
  let B := (Fold.basis Q.realize (-1)).map (selectIso Q.realize (-1))
  let e := literalShiftOddFreeEquiv31 s Q (B.reindex (Fintype.equivFin _))
  exact Module.Free.of_basis ((Pi.basisFun R _).map e.symm)

#print axioms literalShiftOddCoordinates_surjective31
#print axioms literalShiftOddCoordinates_injective31
#print axioms literalShiftOddFreeEquiv31
#print axioms literalShiftFreeCoh_free31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
