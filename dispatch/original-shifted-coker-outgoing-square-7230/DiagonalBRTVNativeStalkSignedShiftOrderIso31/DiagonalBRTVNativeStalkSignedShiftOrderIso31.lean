import HigherReconstruction.DiagonalBRTVNativeStalkSuccessiveShiftIso31
import HigherReconstruction.DiagonalBRTVNativeChainConeShiftGrade31

/-! Compare (M[r])[1] to (M[1])[r] for the same coherent stalk M.
The sign is the sign already in the native shifted cone comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeStalkSignedShiftOrder_base_zero31 (M : Coh R) (i : ℤ)
    (x : (object M).cochain.X i) : (object M).cochain.d i x = 0 := by
  by_cases hi : i+1 = 0
  · letI : Subsingleton ((object M).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial M i (by omega)
    rw [show x = 0 from Subsingleton.elim _ _, map_zero]
  · letI : Subsingleton ((object M).cochain.X (i+1)) :=
      SYStalk.StalkComplex.nonzero_degree_trivial M (i+1) hi
    exact Subsingleton.elim _ _

private theorem actualNativeStalkSignedShiftOrder_d_zero31 (M : Coh R) (n m i : ℤ)
    (x : (nativeShift31 (nativeShift31 (object M) n) m).cochain.X i) :
    (nativeShift31 (nativeShift31 (object M) n) m).cochain.d i x = 0 :=
  (nativeShiftZeroDifferential31 (nativeShift31 (object M) n) m i x).2
    ((nativeShiftZeroDifferential31 (object M) n (i+m) x).2
      (actualNativeStalkSignedShiftOrder_base_zero31 M ((i+m)+n) x))

def actualNativeStalkSignedShiftOrderGrade31 (M : Coh R) (r i : ℤ) :
    (nativeShift31 (nativeShift31 (object M) r) 1).cochain.X i ≃ₗ[R]
      (nativeShift31 (nativeShift31 (object M) 1) r).cochain.X i :=
  actualNativeConeShiftSignedCast31 (object M) r (actualNativeConeShiftIndex31 i r).symm

private theorem actualNativeStalkSignedShiftOrder_chain_ext31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

def actualNativeStalkSignedShiftOrderIso31 (M : Coh R) (r : ℤ) :
    nativeShift31 (nativeShift31 (object M) r) 1 ≅
      nativeShift31 (nativeShift31 (object M) 1) r where
  hom := (show Chain (nativeShift31 (nativeShift31 (object M) r) 1).cochain
      (nativeShift31 (nativeShift31 (object M) 1) r).cochain from {
    app i := (actualNativeStalkSignedShiftOrderGrade31 M r i).toLinearMap
    comm i x := by
      rw [actualNativeStalkSignedShiftOrder_d_zero31,
        actualNativeStalkSignedShiftOrder_d_zero31, map_zero] })
  inv := (show Chain (nativeShift31 (nativeShift31 (object M) 1) r).cochain
      (nativeShift31 (nativeShift31 (object M) r) 1).cochain from {
    app i := (actualNativeStalkSignedShiftOrderGrade31 M r i).symm.toLinearMap
    comm i x := by
      rw [actualNativeStalkSignedShiftOrder_d_zero31,
        actualNativeStalkSignedShiftOrder_d_zero31, map_zero] })
  hom_inv_id := by
    apply actualNativeStalkSignedShiftOrder_chain_ext31
    intro i x
    exact (actualNativeStalkSignedShiftOrderGrade31 M r i).symm_apply_apply x
  inv_hom_id := by
    apply actualNativeStalkSignedShiftOrder_chain_ext31
    intro i x
    exact (actualNativeStalkSignedShiftOrderGrade31 M r i).apply_symm_apply x

theorem actualNativeStalkSignedShiftOrderIso_hom_app31 (M : Coh R) (r i : ℤ)
    (a : (object M).cochain.X ((i+1)+r)) :
    (show Chain (nativeShift31 (nativeShift31 (object M) r) 1).cochain
      (nativeShift31 (nativeShift31 (object M) 1) r).cochain from
        (actualNativeStalkSignedShiftOrderIso31 M r).hom).app i a =
      degreeSign R r • castComponent (object M) (actualNativeConeShiftIndex31 i r).symm a := rfl

def actualNativeStalkConeShiftOutgoingTargetIso31 (M : Coh R) (r : ℤ) :
    nativeShift31 (nativeShift31 (object M) r) 1 ≅ nativeShift31 (object M) (r+1) :=
  actualNativeStalkSignedShiftOrderIso31 M r ≪≫ actualNativeStalkShiftOneThenIso31 M r

#print axioms actualNativeStalkSignedShiftOrderIso31
#print axioms actualNativeStalkSignedShiftOrderIso_hom_app31
#print axioms actualNativeStalkConeShiftOutgoingTargetIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
