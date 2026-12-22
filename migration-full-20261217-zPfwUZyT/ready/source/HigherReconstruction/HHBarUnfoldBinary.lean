import HigherReconstruction.HHBarUnfoldLaurent
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! The suspension sign and the odd tensor sign are distinct. In the formula
below, the first sign is that of b₂ on shifted inputs. The second is exactly
the sign for commuting q^i through the *unsuspended* second factor. -/

variable {m : List A → Letters k A} {f : List A → Letters k B}

theorem binary (d : Bool) (g : A → ℤ) (a b : A) (i j : ℤ)
    (v : Letters k A) (mul : m [a,b] = koszulSign k (g a) • v) :
    lift d g g 1 m [(a,i),(b,j)] =
      koszulSign k (wt d g (a,i)) • koszulSign k (step d*i*(g b+1)) •
        shift (i+j) (move d g (g a + g b + 1) v) := by
  have e : degree (wt d g) [(a,i),(b,j)] + 1 = g a + g b + 1 + step d*(i+j) := by
    simp only [degree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wt]
    ring
  have c : cross d g [(a,i),(b,j)] = step d*i*g b := by simp [cross, origin, degree]
  rw [lift, e, c, shift_move, List.map_cons, List.map_cons, List.map_nil, mul,
    map_smul, map_smul, smul_smul, smul_smul, ← koszulSign_add, ← koszulSign_add]
  have t : wt d g (a,i) + step d*i*(g b+1) = step d*i*g b + g a + 2*(step d*i) := by
    rw [wt]; ring
  rw [t, sign_even]

/-- A fixed supplied strict unit in the parity coordinates. -/
structure Unital (g : A → ℤ) (u : A) (m : List A → Letters k A) : Prop where
  degree : g u = -1
  closed : m [u] = 0
  left : ∀ a, m [u,a] = - Finsupp.single a 1
  right : ∀ a, m [a,u] = koszulSign k (g a) • Finsupp.single a 1
  higher : ∀ w, u ∈ w → 3 ≤ w.length → m w = 0

theorem full_shift (d : Bool) (g : A → ℤ) (a : A) (i : ℤ) :
    shift i (move d g (g a) (Finsupp.single a (1:k))) = Finsupp.single (a,i) 1 := by
  rw [move_single, shift_single]
  simp

theorem Unital.extend {u : A} (hu : Unital g u m) (d : Bool) :
    Unital (wt d g) (u,0) (lift d g g 1 m) := by
  constructor
  · simp [wt, hu.degree]
  · simp [lift, hu.closed]
  · rintro ⟨a,i⟩
    have e : m [u,a] = koszulSign k (g u) • Finsupp.single a 1 := by
      rw [hu.degree, sign_neg_one, neg_one_smul, hu.left]
    rw [binary d g u a 0 i _ e, show wt d g (u,0) = -1 by simp [wt,hu.degree],
      show g u + g a + 1 = g a by rw [hu.degree]; omega, zero_add, full_shift,
      mul_zero, zero_mul, sign_zero, one_smul, sign_neg_one, neg_one_smul]
  · rintro ⟨a,i⟩
    rw [binary d g a u i 0 _ (hu.right a), hu.degree, neg_add_cancel, mul_zero,
      sign_zero, one_smul, show g a + -1 + 1 = g a by omega, add_zero, full_shift]
  · intro w hw e
    rw [lift, hu.higher _ (List.mem_map_of_mem (f:=Prod.fst) hw)
      (by simpa using e), map_zero, smul_zero]

theorem extend_strict {u : A} {v : B} (hu : g u = -1) (hv : h v = -1)
    (hs : HHBarMap.Strict u v f) (d : Bool) :
    HHBarMap.Strict (u,0) (v,0) (lift d g h 0 f) := by
  constructor
  · rw [lift, cross_one, sign_zero, one_smul, List.map_cons, List.map_nil, hs.unit,
      move_single]
    simp [degree, wt, hu, hv]
  · intro w hw e
    rw [lift, hs.higher _ (List.mem_map_of_mem (f:=Prod.fst) hw)
      (by simpa using e), map_zero, smul_zero]

#print axioms binary
#print axioms Unital.extend
#print axioms extend_strict
end HigherReconstruction.Characteristic.Unfold
