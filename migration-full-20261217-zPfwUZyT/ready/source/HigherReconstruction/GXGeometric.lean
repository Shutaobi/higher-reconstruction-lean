import HigherReconstruction.GXFree

/-!
# Convergence and two-sided geometric inverse, coefficientwise
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

def geo (x : Free k J) : ℕ → Free k J
  | 0 => 0
  | n+1 => 1+x*geo x n

theorem geo_comm (x : Free k J) (n : ℕ) : geo x n * x = x * geo x n := by
  induction n with
  | zero => rw [geo,zero_mul,mul_zero]
  | succ n ih => rw [geo,add_mul,mul_add,one_mul,mul_one,mul_assoc,ih]

theorem geo_gap {x : Free k J} (hx : Van 1 x) (m n : ℕ) (hm : n ≤ m) :
    Van n (geo x m - geo x n) := by
  induction n generalizing m with
  | zero => exact Van.zero _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [geo,geo,add_sub_add_left_eq_sub,←mul_sub]
      simpa only [Nat.add_comm 1] using hx.prod (ih m (by omega))

variable [Fintype J]

def geoInv (x : Free k J) : Free k J := fromList (fun w => c k w (geo x (w.length+1)))

theorem geo_limit {x : Free k J} (hx : Van 1 x) (n : ℕ) : Van n (geoInv x - geo x n) := by
  intro w hw
  rw [map_sub,geoInv,fromList_eval]
  have he := geo_gap hx n (w.length+1) (by omega) w (by omega)
  rw [map_sub] at he
  exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

theorem geo_left {x : Free k J} (hx : Van 1 x) : geoInv x = 1 + x*geoInv x := by
  apply free_ext
  intro w
  have h₁ := geo_limit hx (w.length+1+1) w (by omega)
  have h₂ := (geo_limit hx (w.length+1)).mul_l x w (by omega)
  rw [map_sub,geo,map_add] at h₁
  rw [mul_sub,map_sub] at h₂
  rw [sub_eq_zero.mp h₁,map_add,sub_eq_zero.mp h₂]

theorem geo_right {x : Free k J} (hx : Van 1 x) : geoInv x = 1 + geoInv x*x := by
  apply free_ext
  intro w
  have h₁ := geo_limit hx (w.length+1+1) w (by omega)
  have h₂ := (geo_limit hx (w.length+1)).mul_r x w (by omega)
  rw [map_sub,geo,←geo_comm,map_add] at h₁
  rw [sub_mul,map_sub] at h₂
  rw [sub_eq_zero.mp h₁,map_add,sub_eq_zero.mp h₂]

theorem geo_unit {x : Free k J} (hx : Van 1 x) : IsUnit (1-x) := by
  refine ⟨⟨1-x,geoInv x,?_,?_⟩,rfl⟩
  · rw [sub_mul,one_mul];exact sub_eq_iff_eq_add.mpr (geo_left hx)
  · rw [mul_sub,mul_one];exact sub_eq_iff_eq_add.mpr (geo_right hx)

#print axioms geo_unit
end HigherReconstruction.PCDual.GZ.Jacobi
