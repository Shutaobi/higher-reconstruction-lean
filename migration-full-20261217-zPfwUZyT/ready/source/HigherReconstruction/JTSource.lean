import HigherReconstruction.PeifferAdjoin
import HigherReconstruction.OGChain

/-!
# The original universal algebraic h-adjunction as an ordinary dg algebra

The ring is exactly the given RingQuot, with no tensor completion, no
topological quotient, and no replacement of the differential.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.CompletedFiltration HigherReconstruction.HAdjoin
open Ordinary
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (X : Data k Λ)
namespace Source
set_option maxHeartbeats 600000

def part (n : ℤ) : Submodule k X.Q :=
  if n ≤ 0 then X.piece (-n).toNat else ⊥

theorem negative (n : ℕ) : part X (-(n:ℤ)) = X.piece n := by
  rw [part,if_pos (by omega),neg_neg,Int.toNat_natCast]

theorem positive {n : ℤ} (h : 0 < n) {x : X.Q} (hx : x∈part X n) : x=0 := by
  rwa [part,if_neg (by omega),Submodule.mem_bot] at hx

theorem top : (⨆ n : ℤ, part X n) = ⊤ := by
  apply top_unique
  rw [← X.piece_span]
  apply iSup_le
  intro n
  rw [← negative]
  exact le_iSup _ _

theorem direct : DirectSum.IsInternal (part X) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top _ (top X)
  intro i
  apply Submodule.disjoint_def.mpr
  intro a ha hb
  change a ∈ part X i at ha
  rcases le_or_gt i 0 with hi|hi
  · have hk : (⨆ j, ⨆ _ : j ≠ i, part X j) ≤ LinearMap.ker (X.coeffAt (-i).toNat) := by
      apply iSup_le;intro j
      apply iSup_le;intro hji
      intro x hx
      rcases le_or_gt j 0 with hj|hj
      · rw [part,if_pos hj] at hx
        rw [LinearMap.mem_ker,X.coeffAt_piece _ _ hx,if_neg (by omega)]
      · rw [positive X hj hx]
        exact Submodule.zero_mem _
    have he := LinearMap.mem_ker.mp (hk hb)
    rw [part,if_pos hi] at ha
    rwa [X.coeffAt_piece _ _ ha,if_pos rfl] at he
  · exact positive X hi ha

def grade : Grading k X.Q where
  C := part X
  d := X.d
  sq := X.d_sq
  shift := by
    intro i x hx
    rcases lt_trichotomy i 0 with hi|hi|hi
    · rw [part,if_pos (by omega)] at hx
      rw [part,if_pos (by omega),show (-(i+1)).toNat=(-i).toNat-1 from by omega]
      exact X.d_piece x hx
    · subst i
      rw [part,if_pos le_rfl] at hx
      rw [X.d_piece0 x hx]
      exact Submodule.zero_mem _
    · rw [positive X hi hx,map_zero]
      exact Submodule.zero_mem _

def dg : DG k where
  T := X.Q
  gr := grade X
  direct := direct X
  negative := fun h hx => positive X h hx
  one_mem := by
    change (1:X.Q) ∈ part X 0
    rw [part,if_pos le_rfl]
    simpa only [map_one] using X.i_mem 1
  weight := by
    intro i j x y hx hy
    change x ∈ part X i at hx
    change y ∈ part X j at hy
    change x*y ∈ part X (i+j)
    rcases le_or_gt i 0 with hi|hi
    · rcases le_or_gt j 0 with hj|hj
      · rw [part,if_pos hi] at hx
        rw [part,if_pos hj] at hy
        rw [part,if_pos (by omega),show (-(i+j)).toNat=(-j).toNat+(-i).toNat from by omega]
        exact X.piece_mul hx hy
      · rw [positive X hj hy,mul_zero];exact Submodule.zero_mem _
    · rw [positive X hi hx,zero_mul];exact Submodule.zero_mem _
  deriv := by
    intro i x hx y
    change x ∈ part X i at hx
    change X.d (x*y)=X.d x*y+Discrete.parity k i • (x * X.d y)
    rcases le_or_gt i 0 with hi|hi
    · rw [part,if_pos hi] at hx
      exact X.graded_leibniz x y hx
    · rw [positive X hi hx,zero_mul,map_zero,zero_mul,zero_mul,smul_zero,add_zero]

#print axioms direct
#print axioms dg
end Source
end HigherReconstruction.PCDual.Joint
