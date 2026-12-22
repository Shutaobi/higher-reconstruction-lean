import HigherReconstruction.DiagonalBRTVNativeStalkSuccessiveShiftIso31
import HigherReconstruction.DiagonalBRTVNativeChainConeShiftGrade31

/-! Zero-stage normalization on the very same coherent stalk. The
underlying maps are just the original component casts i ↔ i+0. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeStalkZeroShift_sign31 : degreeSign R (0 : ℤ) = 1 := by
  simp [degreeSign]

private theorem actualNativeStalkZeroShift_chain_ext31 {A B : Cochain.{u,u} R}
    {f g : Chain A B} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

private theorem actualNativeStalkZeroShift_cast_loop31 (M : Coh R) {i j : ℤ}
    (e : i = j) (x : (object M).cochain.X i) :
    castComponent (object M) e.symm (castComponent (object M) e x) = x := by
  cases e
  rfl

def actualNativeStalkZeroShiftIso31 (M : Coh R) : object M ≅ nativeShift31 (object M) 0 where
  hom := (show Chain (object M).cochain (nativeShift31 (object M) 0).cochain from {
    app i := castComponent (object M) (add_zero i).symm
    comm i x := by
      change (nativeShift31 (object M) 0).cochain.d i
          (castComponent (object M) (add_zero i).symm x) =
        castComponent (object M) (add_zero (i+1)).symm ((object M).cochain.d i x)
      rw [actualNativeConeShift_shift_d31]
      simp only [actualNativeStalkZeroShift_sign31, one_smul, castComponent_d, castComponent_trans] })
  inv := (show Chain (nativeShift31 (object M) 0).cochain (object M).cochain from {
    app i := castComponent (object M) (add_zero i)
    comm i x := by
      change (object M).cochain.d i (castComponent (object M) (add_zero i) x) =
        castComponent (object M) (add_zero (i+1)) ((nativeShift31 (object M) 0).cochain.d i x)
      rw [actualNativeConeShift_shift_d31]
      simp only [actualNativeStalkZeroShift_sign31, one_smul, castComponent_d, castComponent_trans] })
  hom_inv_id := by
    apply actualNativeStalkZeroShift_chain_ext31
    intro i x
    exact actualNativeStalkZeroShift_cast_loop31 M (add_zero i).symm x
  inv_hom_id := by
    apply actualNativeStalkZeroShift_chain_ext31
    intro i x
    exact actualNativeStalkZeroShift_cast_loop31 M (add_zero i) x

theorem actualNativeStalkZeroShiftIso_hom_app31 (M : Coh R) (i : ℤ)
    (x : (object M).cochain.X i) :
    (show Chain (object M).cochain (nativeShift31 (object M) 0).cochain from
      (actualNativeStalkZeroShiftIso31 M).hom).app i x =
        castComponent (object M) (add_zero i).symm x := rfl

#print axioms actualNativeStalkZeroShiftIso31
#print axioms actualNativeStalkZeroShiftIso_hom_app31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
