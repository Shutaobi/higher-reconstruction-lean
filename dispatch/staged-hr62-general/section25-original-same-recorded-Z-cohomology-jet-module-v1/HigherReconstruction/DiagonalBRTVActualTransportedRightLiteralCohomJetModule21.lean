import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralVariablePowerBoundary21
import HigherReconstruction.DiagonalBRTVNativeScalarBoundaryJet21
import HigherReconstruction.PeifferJetBasis
import Mathlib.Algebra.Module.RingHom

/-! On the already recorded right-Hull Z, its actual native cohomology
action factors through the total-degree formal jet. The same exponent
works in every signed degree: the identity boundaries are fixed before
taking a grade. The cut action is the existing scalar action, not a
new linear structure on the q_R target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open ContactDescent ContactFormal
open SYStalk.OmegaCup31
open scoped Pointwise
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R)

theorem actualTransportedRightLiteralCohomJetModule21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) (order : LiteralStandardTakahashiPublished21 k s)
    (qR : Route ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)) (T₀).supported)
    (Y : (T₀).supported.Obj)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (hZ : qR.carries Z Y) :
    ∃ r : ℕ, ∀ j : ℤ,
      let M := DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j
      let J := Disk.Layer k I r
      ∃ m : Module J M,
        letI : Module J M := m
        letI : Module k M := Module.compHom M (algebraMap k (P k I))
        IsScalarTower (P k I) J M ∧ IsScalarTower k J M ∧
          ∀ (a₀ : P k I) (x : M),
            Adic.cut (k:=k) (ContactFormal.Series.coordIdeal k I) r a₀ • x = a₀ • x := by
  classical
  obtain ⟨N,hN⟩ := actualTransportedRightLiteralCoordinatePowerBoundary21
    s p a hF sq hb order qR Y Z hZ
  let r := Projector.step (Finset.univ : Finset I) N
  have hmax : ContactFormal.Series.coordIdeal k I = IsLocalRing.maximalIdeal (P k I) := by
    calc
      _ = Projector.maxCoord k I := by
        simp only [ContactFormal.Series.coordIdeal, Projector.maxCoord,
          DiagonalPowerBoxes.powers, zero_add, pow_one, Finset.coe_univ, Set.image_univ]
      _ = _ := Projector.maximal (k:=k) (I:=I)
  refine ⟨r,fun j => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,(sub_add_cancel j 1).symm⟩
  let M := DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (i+1)
  let J := Disk.Layer k I r
  let q : P k I →ₐ[k] J := Adic.cut (k:=k) (ContactFormal.Series.coordIdeal k I) r
  have hq : Function.Surjective q :=
    cut_surjective (k:=k) (n:=r) (ContactFormal.Series.coordIdeal k I)
  have hann : (ContactFormal.Series.coordIdeal k I)^r ≤ (⊤ : Submodule (P k I) M).annihilator := by
    apply Submodule.le_annihilator_iff.mpr
    rw [hmax]
    exact Z2.nativeScalarCoordinateBoundaries_totalJet21 (Z2.castProbe Z.val) N hN i
  let act : SMul J M := ⟨fun y x => Function.surjInv hq y • x⟩
  have hagree :
      letI : SMul J M := act
      ∀ (a₀ : P k I) (x : M), q a₀ • x = a₀ • x := by
    letI : SMul J M := act
    intro a₀ x
    let y := Function.surjInv hq (q a₀)
    have hy : q (y-a₀) = 0 := by
      rw [map_sub,show q y = q a₀ from Function.surjInv_eq hq _,sub_self]
    have hz : y-a₀ ∈ (ContactFormal.Series.coordIdeal k I)^r :=
      (cut_zero (k:=k) (n:=r) (ContactFormal.Series.coordIdeal k I)).mp hy
    change y • x = a₀ • x
    rw [← sub_eq_zero, ← sub_smul]
    exact Submodule.mem_annihilator.mp (hann hz) x Submodule.mem_top
  let m : Module J M := by
    letI : SMul J M := act
    exact Function.Surjective.moduleLeft q.toRingHom hq hagree
  refine ⟨m,?_⟩
  letI : Module J M := m
  letI : Module k M := Module.compHom M (algebraMap k (P k I))
  have hread : ∀ a₀ : P k I, ∀ x : M, q a₀ • x = a₀ • x := hagree
  refine ⟨?_,?_,hread⟩
  · exact IsScalarTower.of_algebraMap_smul (fun a₀ x => hread a₀ x)
  · apply IsScalarTower.of_algebraMap_smul
    intro c x
    rw [← q.commutes c]
    exact hread (algebraMap k (P k I) c) x

#print axioms actualTransportedRightLiteralCohomJetModule21

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
