import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerExactRow21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerPushoutCompare21

/-! Fix the exact original closed arrow and the exact projective
middle inclusion used for its signed suspension. Any other bottom
exact row in the same commutative two-row diagram has the same
third Coker, *without* assuming that other square is a pushout.
This is an ordinary R-linear comparison in Takahashi's fixed
standard diagram, not a general stable TR3 or a thick-closure claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u

private theorem originalCokerRows_middleBijective21
    {R X Y Y' Z : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']
    [AddCommGroup Z] [Module R Z]
    (i : X →ₗ[R] Y) (q : Y →ₗ[R] Z) (i' : X →ₗ[R] Y') (q' : Y' →ₗ[R] Z)
    (m : Y →ₗ[R] Y')
    (hi : ∀ x, m (i x) = i' x) (hq : ∀ y, q' (m y) = q y)
    (h : Function.Exact i q) (onto : Function.Surjective q)
    (inj : Function.Injective i') (h' : Function.Exact i' q') :
    Function.Bijective m := by
  constructor
  · intro x y hxy
    have hm : m (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have hz : q (x-y) = 0 := by rw [← hq (x-y),hm,map_zero]
    obtain ⟨w,hw⟩ := (h (x-y)).mp hz
    have hw₀ : w = 0 := inj (calc
      i' w = m (i w) := (hi w).symm
      _ = m (x-y) := congrArg (fun z : Y => m z) hw
      _ = 0 := hm
      _ = i' 0 := (map_zero i').symm)
    exact sub_eq_zero.mp (hw.symm.trans (by rw [hw₀,map_zero]))
  · intro y
    obtain ⟨x,hx⟩ := onto (q' y)
    have hz : q' (y-m x) = 0 := by rw [map_sub,hq x,hx,sub_self]
    obtain ⟨w,hw⟩ := (h' (y-m x)).mp hz
    refine ⟨i w+x,?_⟩
    rw [map_add,hi w,hw,sub_add_cancel]

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedRowsCompareTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedRowsCompareTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_equivOfExactRows21
    (a : (ℒ).ZMap Q T 0) (hnz : Function.Injective (fun x : P k I => F*x))
    {W : Type u} [AddCommGroup W] [Module R W]
    (iW : (s.entryCok T.down).M →ₗ[R] W)
    (bW : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] W)
    (pW : W →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (hl : ∀ x, iW (s.onLiteralClosedCoker31 a x) = bW (literalShiftInclR31 s Q.down x))
    (hr : ∀ z, pW (bW z) = literalSignedShiftQuotientR21 s Q.down z)
    (hinj : Function.Injective iW) (hex : Function.Exact iW pW) :
    ∃ e : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M ≃ₗ[R] W,
      (∀ y, e (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = iW y) ∧
      (∀ z, e (literalStandardClosedCokerBottomR21 s a z) = bW z) ∧
      (∀ x, pW (e x) = s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a) x) := by
  obtain ⟨m,hm,_⟩ := literalStandardClosedCoker_isPushoutR21 (M:=W) s a iW bW hl
  let i := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let q := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  have hp : q = pW.comp m :=
    literalStandardClosedPositive_eqOrdinaryPushoutR21 s a (pW.comp m)
      (fun y => (congrArg (fun w : W => pW w) (hm.1 y)).trans ((hex (iW y)).mpr ⟨y,rfl⟩))
      (fun z => (congrArg (fun w : W => pW w) (hm.2 z)).trans (hr z))
  have hp₀ : ∀ z, pW (m z) = q z := fun z => (LinearMap.congr_fun hp z).symm
  have h := literalStandardClosedCoker_shortExactR21 s a hnz
  have bij := originalCokerRows_middleBijective21 i q iW pW m hm.1 hp₀ h.2.2 h.2.1 hinj hex
  exact ⟨LinearEquiv.ofBijective m bij,hm.1,hm.2,hp₀⟩

#print axioms literalStandardClosedCoker_equivOfExactRows21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
