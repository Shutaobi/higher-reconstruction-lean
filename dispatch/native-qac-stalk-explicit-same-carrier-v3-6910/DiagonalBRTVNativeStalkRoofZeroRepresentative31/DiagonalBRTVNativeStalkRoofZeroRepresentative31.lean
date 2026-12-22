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


private theorem actualNativeStalkRoofCutZero_eq_iff_mem31 (D : Cochain.{u,u} R)
    (x y : D.X 0) :
    (nativeGoodTruncProj31 D 0).app 0 x = (nativeGoodTruncProj31 D 0).app 0 y ↔
      x-y ∈ boundaries D 0 := by
  calc
    _ ↔ x-y ∈ nativeGoodTruncIdeal31 D 0 0 := Submodule.Quotient.eq _
    _ ↔ _ := by
      rw [nativeGoodTruncIdeal31, if_neg (lt_irrefl (0 : ℤ)), if_pos rfl,
        nativeGoodTruncBoundaries_eq31]

private theorem actualNativeStalkRoofQuasiLiftAt31 {A D : Cochain.{u,u} R}
    (s : Chain A D) (hs : Quasi s) (i : ℤ) (z : D.X i) (hz : D.d i z = 0) :
    ∃ x : A.X i, z - s.app i x ∈ boundaries D i := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
  obtain ⟨x, _, v, hv⟩ := hs.lift j z hz
  exact ⟨x, (boundary_at (D:=D) (n:=j) _).2
    ⟨v, eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hv)⟩⟩

private theorem actualNativeStalkRoofQuasiDetectAt31 {A D : Cochain.{u,u} R}
    (s : Chain A D) (hs : Quasi s) (i : ℤ) (x : A.X i) (hx : A.d i x = 0)
    (h : s.app i x ∈ boundaries D i) : x ∈ boundaries A i := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
  exact (boundary_at (D:=A) (n:=j) _).2
    (hs.detect j x hx ((boundary_at (D:=D) (n:=j) _).1 h))

theorem actualNativeStalkRoofTruncRep_existsUnique31 {N : Coh R} {D : Cochain.{u,u} R}
    (s : Chain (StalkComplex.single N) D) (hs : Quasi s)
    (z : D.X 0) (hz : D.d 0 z = 0) :
    ∃! y : N.M, (nativeGoodTruncProj31 D 0).app 0 z =
      (nativeGoodTruncProj31 D 0).app 0 (s.app 0 y) := by
  obtain ⟨x₀, hx₀⟩ := actualNativeStalkRoofQuasiLiftAt31 s hs 0 z hz
  let x : N.M := x₀
  have hx : z - s.app 0 x ∈ boundaries D 0 := hx₀
  have hq := (actualNativeStalkRoofCutZero_eq_iff_mem31 D z (s.app 0 x)).2 hx
  refine ⟨x, hq, ?_⟩
  intro y hy
  have hmem : s.app 0 y - s.app 0 x ∈ boundaries D 0 :=
    (actualNativeStalkRoofCutZero_eq_iff_mem31 D (s.app 0 y) (s.app 0 x)).1
      (hy.symm.trans hq)
  have hdiff : s.app 0 (y-x) ∈ boundaries D 0 := by
    rw [map_sub]
    exact hmem
  have hb : y-x ∈ boundaries (StalkComplex.single N) 0 :=
    actualNativeStalkRoofQuasiDetectAt31 s hs 0 (y-x) (by rfl) hdiff
  change y-x ∈ LinearMap.range
    (atD (StalkComplex.single N) ((0 : ℤ)-1) 0 (by omega)) at hb
  obtain ⟨v, hv⟩ := hb
  have hv₀ : v = 0 := @Subsingleton.elim _
    (StalkComplex.nonzero_degree_trivial N ((0 : ℤ)-1) (by omega)) v 0
  rw [hv₀, map_zero] at hv
  exact sub_eq_zero.mp hv.symm

#print axioms actualNativeStalkRoofCutZero_eq_iff31
#print axioms actualNativeStalkRoofTruncRep_existsUnique31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
