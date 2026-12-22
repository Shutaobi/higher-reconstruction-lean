import HigherReconstruction.DiagonalBRTVFoldTateCutRead31
import HigherReconstruction.DiagonalBRTVFoldTateFiniteEliminate31

/-! The finite coordinate elimination applies to the same low Tate
complex cut out of the original reduced Fold. Its square comes from
the actual Fold and its cut commutation, not an extra assumed square.
This discharges the concrete low Tate negative-exactness input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalWeights
open DiagonalMixed PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

theorem pointTateRowD31_read_actual (n : ℤ) (hn : n≤0) (x : PointParityRows31 hb → R) :
    pointParityUniform31 hb n (pointLowTateCut31 hb n (pointParityD31 s hb x)) =
      pointTateRowD31 (b:=b) s n (pointParityUniform31 hb (n-1) x) := by
  classical
  funext i
  rw [pointTateRowD31_read]
  by_cases hm : pointTateRowMask31 n i
  · have hp : len I i%2=(n-1+1)%2 := by have h := hm.2.2; omega
    have hl : len I i≤-(n-1+1) := by have h := hm.2.1; omega
    have he := pointTateUniformD31_at s hb (n-1) (by omega) x i hp hl
    rw [show n-1+1=n by omega] at he
    rw [if_pos hm]
    exact he
  · rw [if_neg hm]
    by_cases hp : len I i%2=n%2
    · have hl : -n < len I i := lt_of_not_ge (fun hh => hm ⟨hn,hh,hp⟩)
      exact pointParityUniform31_low_zero hb n
        ⟨pointLowTateCut31 hb n (pointParityD31 s hb x), pointLowTateCut31_mem hb n _⟩ i hl
    · exact pointParityUniform31_wrong hb n _ i hp

include hb in
theorem pointTateRowD31_square_actual (n : ℤ) (hn : n+1≤0)
    (v : Leg I → R) (hv : PointTateRowsAt31 (n-1) v) :
    pointTateRowD31 (b:=b) s (n+1) (pointTateRowD31 (b:=b) s n v) = 0 := by
  let Y := pointParityEmbed31 hb (n-1) v
  let Z := pointLowTateCut31 hb n (pointParityD31 s hb Y)
  have hY : pointParityUniform31 hb (n-1) Y = v := pointParityUniform31_embed hb (n-1) v hv.2
  have hYf := pointLowTate_full_of_mem31 hb (n-1) Y
    (pointParityEmbed31_mem_low hb (n-1) (by omega) v hv.1)
  have hFull := pointParityD31_full s hb (n-1) (by omega) Y hYf
  rw [show n-1+1=n by omega] at hFull
  have hZ : pointParityUniform31 hb n Z = pointTateRowD31 (b:=b) s n v := by
    have h := pointTateRowD31_read_actual s hb n (by omega) Y
    rw [hY] at h
    exact h
  have hZ' := pointTateRowD31_read_actual s hb (n+1) hn Z
  rw [show n+1-1=n by omega,hZ] at hZ'
  have hD : pointLowTateCut31 hb (n+1) (pointParityD31 s hb Z) = 0 := by
    change pointLowTateCut31 hb (n+1) (pointParityD31 s hb
      (pointLowTateCut31 hb n (pointParityD31 s hb Y))) = 0
    rw [pointLowTateCut31_comm s hb n _ hFull, pointParityD31_square s hb, map_zero]
  rw [hD,pointParityUniform31_zero] at hZ'
  exact hZ'.symm

theorem pointLowTateExactNegative31_actual (hF : F ≠ 0) :
    ∀ (n : ℤ) (_ : n<0) (x : pointLowTateTerm31 (R:=R) hb n),
      pointLowTateCut31 hb (n+1) (pointParityD31 s hb x.val) = 0 →
        ∃ y : pointLowTateTerm31 (R:=R) hb (n-1),
          pointLowTateCut31 hb n (pointParityD31 s hb y.val) = x.val := by
  intro n hn x hx
  let v := pointParityUniform31 hb n x.val
  have hv : PointTateRowsAt31 n v :=
    ⟨pointParityUniform31_low_zero hb n x, pointParityUniform31_wrong hb n x.val⟩
  have hD : pointTateRowD31 (b:=b) s (n+1) v=0 := by
    have he := pointTateRowD31_read_actual s hb (n+1) (by omega) x.val
    rw [show n+1-1=n by omega,hx,pointParityUniform31_zero] at he
    exact he.symm
  obtain ⟨y,hy,hyD⟩ := pointTateRowD31_exact_of_square s hb hF n hn
    (pointTateRowD31_square_actual s hb n (by omega)) v hv hD
  let Y : pointLowTateTerm31 (R:=R) hb (n-1) :=
    ⟨pointParityEmbed31 hb (n-1) y,pointParityEmbed31_mem_low hb (n-1) (by omega) y hy.1⟩
  let Z : pointLowTateTerm31 (R:=R) hb n :=
    ⟨pointLowTateCut31 hb n (pointParityD31 s hb Y.val), pointLowTateCut31_mem hb n _⟩
  have hY : pointParityUniform31 hb (n-1) Y.val = y := pointParityUniform31_embed hb (n-1) y hy.2
  have hZ : pointParityUniform31 hb n Z.val = pointParityUniform31 hb n x.val := by
    have hh := pointTateRowD31_read_actual s hb n hn.le Y.val
    rw [hY,hyD] at hh
    exact hh
  exact ⟨Y,congrArg Subtype.val (pointParityUniform31_injective_low hb n Z x hZ)⟩

#print axioms pointTateRowD31_read_actual
#print axioms pointTateRowD31_square_actual
#print axioms pointLowTateExactNegative31_actual
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
