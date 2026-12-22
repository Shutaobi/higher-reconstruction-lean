import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerR21

/-! The actual original finite-free cover *ending* at Coker Q and its
dual-exact kernel row. Start with the signed slice at ΣQ; change only
its target using the checked same-R identification Coker(Σ²Q)≃Coker Q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
  {F : P k I} (s : Fibre k R F) (Q : Z2.Label F)
local notation "K₀" => (Factor.literalSuspendFactor31 Q.down)
local notation "K₁" => (ULift.up (K₀) : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalFrobeniusCokerFreeCoverSlice21 (aAff : Affine F) :
    Slice R (s.entryCok (K₀)).M (s.literalShiftFreeCoh31 (K₀)).M (s.entryCok Q.down).M := by
  let r := literalSignedShiftSlice21 s (K₁) aAff
  let e := literalDoubleSuspendCokerR21 s Q.down
  refine { i := r.i
           p := e.toLinearMap.comp r.p
           inj := r.inj
           onto := e.surjective.comp r.onto
           exactness := ?_ }
  intro z
  change e (r.p z) = 0 ↔ ∃ x, r.i x = z
  have he : e (r.p z) = 0 ↔ r.p z = 0 := by
    constructor
    · intro h
      exact e.injective (h.trans (map_zero e).symm)
    · intro h
      exact (congrArg e h).trans (map_zero e)
  exact he.trans (r.exactness z)

theorem literalFrobeniusCokerFreeCover_arrows21 (aAff : Affine F) :
    let c := literalFrobeniusCokerFreeCoverSlice21 s Q aAff
    c.i = literalShiftInclR31 s (K₀) ∧
      c.p = (literalDoubleSuspendCokerR21 s Q.down).toLinearMap.comp
        (literalSignedShiftQuotientR21 s (K₀)) :=
  ⟨rfl,rfl⟩

theorem literalFrobeniusCokerFreeCover_extendsR21 (aAff : Affine F) :
    (literalFrobeniusCokerFreeCoverSlice21 s Q aAff).Extends R := by
  intro v
  obtain ⟨l,hl⟩ := literalSignedShift_extendsScalar21 s (K₁) aAff.nonzerodivisor v
  exact ⟨l,LinearMap.congr_fun hl⟩

#print axioms literalFrobeniusCokerFreeCoverSlice21
#print axioms literalFrobeniusCokerFreeCover_arrows21
#print axioms literalFrobeniusCokerFreeCover_extendsR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
