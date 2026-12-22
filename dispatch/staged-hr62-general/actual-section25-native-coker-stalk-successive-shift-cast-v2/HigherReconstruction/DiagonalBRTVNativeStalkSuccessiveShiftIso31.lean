import HigherReconstruction.DiagonalBRTVNativeIntegralShiftChain31
import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! Compare successive shifts of the actual coherent stalk by exact
component transport. This stalk-only construction does not require a
signed composition law for arbitrary cochains or any second shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeSuccessiveStalk_d_zero31 (M : Coh R) (i : ℤ)
    (x : (object M).cochain.X i) : (object M).cochain.d i x = 0 := by
  by_cases hi : i+1 = 0
  · letI : Subsingleton ((object M).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial M i (by omega)
    rw [show x = 0 from Subsingleton.elim _ _, map_zero]
  · letI : Subsingleton ((object M).cochain.X (i+1)) :=
      SYStalk.StalkComplex.nonzero_degree_trivial M (i+1) hi
    exact Subsingleton.elim _ _

private theorem actualNativeSuccessiveStalkShift_d_zero31 (M : Coh R) (r i : ℤ)
    (x : (nativeShift31 (object M) r).cochain.X i) :
    (nativeShift31 (object M) r).cochain.d i x = 0 :=
  (nativeShiftZeroDifferential31 (object M) r i x).2
    (actualNativeSuccessiveStalk_d_zero31 M (i+r) x)

private theorem actualNativeSuccessiveStalkShiftTwo_d_zero31 (M : Coh R) (r i : ℤ)
    (x : (nativeShift31 (nativeShift31 (object M) 1) r).cochain.X i) :
    (nativeShift31 (nativeShift31 (object M) 1) r).cochain.d i x = 0 :=
  (nativeShiftZeroDifferential31 (nativeShift31 (object M) 1) r i x).2
    (actualNativeSuccessiveStalkShift_d_zero31 M 1 (i+r) x)

private def actualNativeStalkShiftOneThenHom31 (M : Coh R) (r : ℤ) :
    nativeShift31 (nativeShift31 (object M) 1) r ⟶ nativeShift31 (object M) (r+1) :=
  (show Chain (nativeShift31 (nativeShift31 (object M) 1) r).cochain
      (nativeShift31 (object M) (r+1)).cochain from {
    app i := castComponent (object M) (add_assoc i r 1)
    comm i x := by
      change (nativeShift31 (object M) (r+1)).cochain.d i
          (castComponent (object M) (add_assoc i r 1) x) =
        castComponent (object M) (add_assoc (i+1) r 1)
          ((nativeShift31 (nativeShift31 (object M) 1) r).cochain.d i x)
      rw [actualNativeSuccessiveStalkShift_d_zero31,
        actualNativeSuccessiveStalkShiftTwo_d_zero31, map_zero] })

private def actualNativeStalkShiftOneThenInv31 (M : Coh R) (r : ℤ) :
    nativeShift31 (object M) (r+1) ⟶ nativeShift31 (nativeShift31 (object M) 1) r :=
  (show Chain (nativeShift31 (object M) (r+1)).cochain
      (nativeShift31 (nativeShift31 (object M) 1) r).cochain from {
    app i := castComponent (object M) (add_assoc i r 1).symm
    comm i x := by
      change (nativeShift31 (nativeShift31 (object M) 1) r).cochain.d i
          (castComponent (object M) (add_assoc i r 1).symm x) =
        castComponent (object M) (add_assoc (i+1) r 1).symm
          ((nativeShift31 (object M) (r+1)).cochain.d i x)
      rw [actualNativeSuccessiveStalkShiftTwo_d_zero31,
        actualNativeSuccessiveStalkShift_d_zero31, map_zero] })

private theorem actualNativeStalkShiftChain_ext31 {A B : Cochain.{u,u} R}
    {g h : Chain A B} (e : ∀ i x, g.app i x = h.app i x) : g = h := by
  have he : g.app = h.app := funext (fun i => LinearMap.ext (e i))
  cases g
  cases h
  cases he
  rfl

private theorem actualNativeStalkShiftCast_loop31 (M : Coh R) {i j : ℤ} (e : i = j)
    (x : (object M).cochain.X i) :
    castComponent (object M) e.symm (castComponent (object M) e x) = x := by
  cases e
  rfl

def actualNativeStalkShiftOneThenIso31 (M : Coh R) (r : ℤ) :
    nativeShift31 (nativeShift31 (object M) 1) r ≅ nativeShift31 (object M) (r+1) where
  hom := actualNativeStalkShiftOneThenHom31 M r
  inv := actualNativeStalkShiftOneThenInv31 M r
  hom_inv_id := by
    apply actualNativeStalkShiftChain_ext31
    intro i x
    exact actualNativeStalkShiftCast_loop31 M (add_assoc i r 1) x
  inv_hom_id := by
    apply actualNativeStalkShiftChain_ext31
    intro i x
    exact actualNativeStalkShiftCast_loop31 M (add_assoc i r 1).symm x

theorem actualNativeStalkShiftOneThenIso_hom_app31 (M : Coh R) (r i : ℤ)
    (x : (nativeShift31 (nativeShift31 (object M) 1) r).cochain.X i) :
    (show Chain (nativeShift31 (nativeShift31 (object M) 1) r).cochain
      (nativeShift31 (object M) (r+1)).cochain from
        (actualNativeStalkShiftOneThenIso31 M r).hom).app i x =
      castComponent (object M) (add_assoc i r 1) x := rfl

theorem actualNativeStalkShiftOneThenIso_inv_app31 (M : Coh R) (r i : ℤ)
    (x : (nativeShift31 (object M) (r+1)).cochain.X i) :
    (show Chain (nativeShift31 (object M) (r+1)).cochain
      (nativeShift31 (nativeShift31 (object M) 1) r).cochain from
        (actualNativeStalkShiftOneThenIso31 M r).inv).app i x =
      castComponent (object M) (add_assoc i r 1).symm x := rfl

#print axioms actualNativeStalkShiftOneThenIso31
#print axioms actualNativeStalkShiftOneThenIso_hom_app31
#print axioms actualNativeStalkShiftOneThenIso_inv_app31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
