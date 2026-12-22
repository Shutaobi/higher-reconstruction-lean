import HigherReconstruction.DiagonalKunnethFactor

/-! # Signed homotopies on the actual algebraic tensor totalization -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}

variable (C D : Cochain.{u,v} k)

theorem left_homotopy (n : ℤ) (u : space C D (n+1)) :
    diff C D n (homL C D n u) + homL C D (n+1) (diff C D (n+1) u) + projL C D (n+1) u = u := by
  induction u using induction_space C D with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    conv_rhs => rw [← hx,← hy]
    abel
  | basic i x y =>
    obtain ⟨j,rfl⟩ : ∃ j : Place n, i=j.l := ⟨i.prevL,i.prevL_l.symm⟩
    rw [homL_l,diff_pure,diff_pure,map_add,twist_map,homL_l,projL_pure]
    erw [homL_l C D j.r x (D.d j.q y)]
    change _ + (_ + twist (j.p+1) _) + pure C D j.l (proj C (j.p+1) x) y = _
    rw [proj_eq,map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,twist_succ]
    simp only [Place.r,Place.l]
    abel

theorem right_homotopy (n : ℤ) (u : space C D (n+1)) :
    diff C D n (homR C D n u) + homR C D (n+1) (diff C D (n+1) u) + projR C D (n+1) u = u := by
  induction u using induction_space C D with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    conv_rhs => rw [← hx,← hy]
    abel
  | basic i x y =>
    obtain ⟨j,rfl⟩ : ∃ j : Place n, i=j.r := ⟨i.prevR,i.prevR_r.symm⟩
    rw [homR_r,twist_map,diff_pure,diff_pure,map_add,twist_map,homR_r,projR_pure]
    erw [homR_r C D j.l (C.d j.p x) y]
    change _ + (twist (j.p+1) _ + twist j.p (twist j.p _)) +
      pure C D j.r x (proj D (j.q+1) y) = _
    rw [proj_eq,map_sub,map_sub,twist_succ]
    simp only [Place.r,Place.l]
    unfold twist
    split <;> abel

#print axioms left_homotopy
#print axioms right_homotopy
end
end HigherReconstruction.DiagonalTensor
