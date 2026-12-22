import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncQuasi31
import HigherReconstruction.DiagonalBRTVSYStalkStalkComplex

/-! For a quasi from the actual degree-zero stalk, lifting a closed
degree-zero cycle to the stalk modulo the actual cut ideal is unique.
This is the fixed grade of the original ordinary left roof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
open DiagonalTower DiagonalEnriched
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeStalkRoofCutZero_eq_iff31 (D : Cochain.{u,u} R) (x y : D.X 0) :
    (nativeGoodTruncProj31 D 0).app 0 x = (nativeGoodTruncProj31 D 0).app 0 y ↔
      ∃ v : D.X (-1), D.d (-1) v = x-y := by
  calc
    _ ↔ x-y ∈ nativeGoodTruncIdeal31 D 0 0 := Submodule.Quotient.eq _
    _ ↔ x-y ∈ boundaries D 0 := by
      rw [nativeGoodTruncIdeal31, if_neg (lt_irrefl (0 : ℤ)), if_pos rfl,
        nativeGoodTruncBoundaries_eq31]
    _ ↔ _ := boundary_at (D:=D) (n:=(-1 : ℤ)) (x-y)

theorem actualNativeStalkRoofTruncRep_existsUnique31 {N : Coh R} {D : Cochain.{u,u} R}
    (s : Chain (StalkComplex.single N) D) (hs : Quasi s)
    (z : D.X 0) (hz : D.d 0 z = 0) :
    ∃! y : N.M, (nativeGoodTruncProj31 D 0).app 0 z =
      (nativeGoodTruncProj31 D 0).app 0 (s.app 0 y) := by
  obtain ⟨x, _, v, hv⟩ := hs.lift (-1) z hz
  change s.app 0 x + D.d (-1) v = z at hv
  have hx := (actualNativeStalkRoofCutZero_eq_iff31 D z (s.app 0 x)).2
    ⟨v, eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hv)⟩
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hq := hy.symm.trans hx
  obtain ⟨w, hw⟩ := (actualNativeStalkRoofCutZero_eq_iff31 D (s.app 0 y) (s.app 0 x)).1 hq
  have hdiff : D.d (-1) w = s.app ((-1 : ℤ)+1) (y-x) :=
    hw.trans ((s.app 0).map_sub y x).symm
  obtain ⟨a, ha⟩ := hs.detect (-1) (y-x) (by rfl) ⟨w, hdiff⟩
  change (0 : N.M) = y-x at ha
  exact sub_eq_zero.mp ha.symm

#print axioms actualNativeStalkRoofCutZero_eq_iff31
#print axioms actualNativeStalkRoofTruncRep_existsUnique31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
