import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneKernel31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeCochain31
import HigherReconstruction.DiagonalBRTVAmbientFiniteSelfInjectiveCochain31

/-! Support is inherited on the actual coextended carriers by the
original injective evaluation at one. This applies before truncating
the cochain, including to degree one when the ambient length is zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreQuotientHomCochain_subsingleton_of_ambient31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (i : ℤ) (h : Subsingleton (J.X i)) :
    Subsingleton ((actualFibreQuotientHomCochain31 s J).X i) := by
  letI : Subsingleton (J.X i) := h
  let e : actualFibreCoextendRestricted31 s (actualAmbientModuleCatAt31 J i) →ₗ[S] J.X i :=
    actualFibreCoextendEvalOne31 s (actualAmbientModuleCatAt31 J i)
  constructor
  intro x y
  have he : e x = e y := Subsingleton.elim _ _
  exact actualFibreCoextendEvalOne_injective31 s (actualAmbientModuleCatAt31 J i) he

theorem actualFibreQuotientHomFiniteAmbient_negative31 [Fintype I] (s : Fibre k R F)
    (a : Affine F) (j : ℕ) :
    Subsingleton ((actualFibreQuotientHomCochain31 s (actualAmbientFiniteSelfInjectiveCochain31 a)).X
      (Int.negSucc j)) :=
  actualFibreQuotientHomCochain_subsingleton_of_ambient31 s (actualAmbientFiniteSelfInjectiveCochain31 a)
    (Int.negSucc j) (actualAmbientFiniteSelfInjectiveCochain_negative31 a j)

theorem actualFibreQuotientHomFiniteAmbient_above31 [Fintype I] (s : Fibre k R F)
    (a : Affine F) (j : ℕ) (hj : Fintype.card I < j) :
    Subsingleton ((actualFibreQuotientHomCochain31 s (actualAmbientFiniteSelfInjectiveCochain31 a)).X
      (Int.ofNat j)) :=
  actualFibreQuotientHomCochain_subsingleton_of_ambient31 s (actualAmbientFiniteSelfInjectiveCochain31 a)
    (Int.ofNat j) (actualAmbientFiniteSelfInjectiveCochain_above31 a j hj)

theorem actualFibreQuotientHomFiniteAmbient_one_of_card_zero31 [Fintype I] (s : Fibre k R F)
    (a : Affine F) (hcard : Fintype.card I = 0) :
    Subsingleton ((actualFibreQuotientHomCochain31 s (actualAmbientFiniteSelfInjectiveCochain31 a)).X
      (0+1)) :=
  actualFibreQuotientHomFiniteAmbient_above31 s a 1 (by
    rw [hcard]
    exact Nat.zero_lt_one)

#print axioms actualFibreQuotientHomCochain_subsingleton_of_ambient31
#print axioms actualFibreQuotientHomFiniteAmbient_negative31
#print axioms actualFibreQuotientHomFiniteAmbient_above31
#print axioms actualFibreQuotientHomFiniteAmbient_one_of_card_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
