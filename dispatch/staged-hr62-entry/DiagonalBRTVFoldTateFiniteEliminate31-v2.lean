import HigherReconstruction.DiagonalBRTVFoldTateLeadingSlot31

/-! Finite ascending exterior elimination. The source of the square
relation is kept explicit: the next module proves it by comparing this
coordinate read with the actual low Fold differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalMixed
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {b : I → P k I}

theorem pointTateRowD31_exact_of_square (hb : Splits F b) (hF : F ≠ 0) (n : ℤ) (hn : n<0)
    (hdd : ∀ y : Leg I → R, PointTateRowsAt31 (n-1) y →
      pointTateRowD31 (b:=b) s (n+1) (pointTateRowD31 (b:=b) s n y)=0)
    (x : Leg I → R) (hx : PointTateRowsAt31 n x)
    (hD : pointTateRowD31 (b:=b) s (n+1) x=0) :
    ∃ y : Leg I → R, PointTateRowsAt31 (n-1) y ∧ pointTateRowD31 (b:=b) s n y=x := by
  let m := (-n).toNat
  have hm : (m:ℤ)=-n := Int.toNat_of_nonneg (by omega)
  have main : ∀ N q : ℕ, q+N=m+1 → ∀ v : Leg I → R, PointTateRowsAt31 n v →
      PointTateRowsLower31 (q:ℤ) v → pointTateRowD31 (b:=b) s (n+1) v=0 →
      ∃ y : Leg I → R, PointTateRowsAt31 (n-1) y ∧ pointTateRowD31 (b:=b) s n y=v := by
    intro N
    induction N with
    | zero =>
      intro q hq v hv hlow _
      have hzero : v=0 := by
        funext i
        by_cases hi : len I i < (q:ℤ)
        · exact hlow i hi
        · exact hv.1 i (by omega)
      exact ⟨0,pointTateRowsAt31_zero (n-1), (pointTateRowD31_zero (b:=b) s n).trans hzero.symm⟩
    | succ N ih =>
      intro q hq v hv hlow hd
      have hq' : (q:ℤ) ≤ -n := by omega
      by_cases hp : (q:ℤ)%2=n%2
      · obtain ⟨y,hy,hyLow⟩ := pointTateRowD31_erase_slot s hb hF n (q:ℤ) hn
          (by omega) hq' hp v hlow hd
        let w := v-pointTateRowD31 (b:=b) s n y
        have hw : PointTateRowsAt31 n w :=
          pointTateRowsAt31_sub n v _ hv (pointTateRowD31_rows (b:=b) s n y)
        have hwLow : PointTateRowsLower31 ((q+1:ℕ):ℤ) w := by
          simpa only [Int.natCast_add, Int.natCast_one] using hyLow
        have hwd : pointTateRowD31 (b:=b) s (n+1) w=0 := by
          change pointTateRowD31 (b:=b) s (n+1) (v-pointTateRowD31 (b:=b) s n y)=0
          rw [pointTateRowD31_sub,hd,hdd y hy,sub_zero]
        obtain ⟨z,hz,hzD⟩ := ih (q+1) (by omega) w hw hwLow hwd
        refine ⟨y+z,pointTateRowsAt31_add (n-1) y z hy hz,?_⟩
        rw [pointTateRowD31_add,hzD]
        change pointTateRowD31 (b:=b) s n y + (v-pointTateRowD31 (b:=b) s n y)=v
        abel
      · apply ih (q+1) (by omega) v hv _ hd
        intro i hi
        by_cases h : len I i < (q:ℤ)
        · exact hlow i h
        · have he : len I i=(q:ℤ) := by omega
          exact hv.2 i (he.symm ▸ hp)
  exact main (m+1) 0 (by omega) x hx
    (fun i hi => ((not_lt_of_ge (pointExteriorLen31_nonneg i)) hi).elim) hD

#print axioms pointTateRowD31_exact_of_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
