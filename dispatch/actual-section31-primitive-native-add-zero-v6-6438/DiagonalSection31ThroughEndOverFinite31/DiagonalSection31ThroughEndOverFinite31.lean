import HigherReconstruction.DiagonalSection31ThroughEndFiniteCoordinate31
import HigherReconstruction.DiagonalSection31KSCompositionScalar31
import HigherReconstruction.DiagonalDGAClasses

/-! Transport the original matrix coefficients to the original
field-linear dg End via restriction of coefficients on the very same
hom complexes. Finite-dimensionality of all target degrees gives
finite-dimensionality of the source degree-zero ring. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalCurved DiagonalTower DiagonalWeights DiagonalDGA

universe u v w
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
  {p : FormalDiagonalHessian.Periodic A} {U V : DiagonalRight.Probe A p} {B : Type w} [Fintype B]
  (a : Through U V B) (φ : k →+* A)

theorem Through.endRead_smul31 (b c : B) (r : A) (z : Hom U U 0) :
    a.endRead31 b c (r • z) = r • a.endRead31 b c z := by
  simp only [a.endRead_apply31,comp_smul_right31,comp_smul_left31]

def Through.endReadOver31 (b c : B) :
    H0 (Endk φ U) →ₗ[k] DiagonalClasses.H (Endk φ V).c (a.i b+a.j c) where
  toFun z := reduceH φ (Characteristic.Upper.H V V) _
    (a.endRead31 b c ((reduceH φ (Characteristic.Upper.H U U) 0).symm z))
  map_add' x y := by
    let au : Hom U U 0 ≃+ H0 (Endk φ U) := reduceH φ (Characteristic.Upper.H U U) 0
    let av : Hom V V (a.i b+a.j c) ≃+ DiagonalClasses.H (Endk φ V).c (a.i b+a.j c) :=
      reduceH φ (Characteristic.Upper.H V V) (a.i b+a.j c)
    change av (a.endRead31 b c (au.symm (x+y))) =
      av (a.endRead31 b c (au.symm x)) + av (a.endRead31 b c (au.symm y))
    rw [au.symm.map_add x y,(a.endRead31 b c).map_add,av.map_add]
  map_smul' r z := by
    let au := reduceH φ (Characteristic.Upper.H U U) 0
    have e : au.symm (r • z) = φ r • au.symm z := by
      apply au.injective
      dsimp only [au]
      rw [AddEquiv.apply_symm_apply,reduceH_smul,AddEquiv.apply_symm_apply]
    change (reduceH φ (Characteristic.Upper.H V V) _) (a.endRead31 b c (au.symm (r • z))) =
      r • (reduceH φ (Characteristic.Upper.H V V) _) (a.endRead31 b c (au.symm z))
    rw [e,a.endRead_smul31,reduceH_smul]

include a in
theorem Through.finite_hZero_over31
    (fin : ∀ n : ℤ, Module.Finite k (DiagonalClasses.H (Endk φ V).c n)) :
    Module.Finite k (H0 (Endk φ U)) := by
  let E := fun t : B × B => DiagonalClasses.H (Endk φ V).c (a.i t.1+a.j t.2)
  letI : ∀ t : B × B, Module.Finite k (E t) := fun t => fin (a.i t.1+a.j t.2)
  let F : H0 (Endk φ U) →ₗ[k] ((t : B × B) → E t) :=
    LinearMap.pi (fun t => a.endReadOver31 φ t.1 t.2)
  refine Module.Finite.of_injective F ?_
  intro x y h
  have h₀ : F (x-y)=0 := by rw [map_sub,h,sub_self]
  let r := reduceH φ (Characteristic.Upper.H U U) 0
  have t : r.symm (x-y)=0 := by
    apply a.endRead_detect_zero31
    intro b c
    let s := reduceH φ (Characteristic.Upper.H V V) (a.i b+a.j c)
    have e := congrFun h₀ (b,c)
    change s (a.endRead31 b c (r.symm (x-y)))=0 at e
    exact s.injective (e.trans (map_zero s).symm)
  have hz : r.symm (0 : H0 (Endk φ U)) = (0 : Hom U U 0) := by
    have hadd := r.symm.map_add (0 : H0 (Endk φ U)) (0 : H0 (Endk φ U))
    rw [zero_add] at hadd
    exact (add_left_cancel ((add_zero (r.symm 0)).trans hadd)).symm
  exact sub_eq_zero.mp (r.symm.injective (t.trans hz.symm))

#print axioms Through.endReadOver31
#print axioms Through.finite_hZero_over31
end HigherReconstruction.PointRecovery.KS
end
