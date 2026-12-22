import HigherReconstruction.DiagonalExpJacobi

/-! # Finite exponential preserves the original bracket and adds strict twists -/
noncomputable section
namespace HigherReconstruction.Characteristic.AlgebraBar
open BarTriangular BarCoderivation BarDesuspension HHBarMap FlowExp
variable {k A : Type*} [Field k] {g : A → ℤ} (B : AlgebraBar k g)
    {p q : ℤ} {w v : B.cycles 0} {r : ℕ}
set_option maxHeartbeats 700000
variable [CharZero k]

omit [CharZero k] in
theorem stops_ad (h : B.Expires r w) (x : B.HH p) : Stops (B.ad w p) x (r/2) :=
  fun n hn => h p x n (by omega)

theorem exp_bracket (h : B.Expires r w) (x : B.HH p) (y : B.HH q) (t : k) :
    B.expAt r w (B.bracket p q x y) t =
      B.bracket p q (B.expAt r w x t) (B.expAt r w y t) := by
  have d : Leibniz (B.ad w p) (B.ad w q) (B.ad w (p+q)) (B.liePart p q) x y :=
    fun _ _ => B.ad_bracket w _ _
  exact exp_mul t d (B.stops_ad h x) (B.stops_ad h y) (B.stops_ad h (B.bracket p q x y))

theorem exp_join (hv : B.Strict v) (hw : B.Strict w) (ev : B.Expires r v)
    (ew : B.Expires r w) (e : B.Expires r (v+w)) (x : B.HH p) (t : k) :
    B.expAt r (v+w) x t = B.expAt r v (B.expAt r w x t) t := by
  have d := B.stops_ad e x
  rw [B.ad_add] at d
  change Exp (B.ad (v+w) p) x t (r/2) = _
  rw [B.ad_add]
  exact exp_add x t (B.ad_comm hw hv p) (fun y => B.stops_ad ev y) (B.stops_ad ew x) d

omit [CharZero k] in
theorem strict_action (hw : B.Strict w) {x : B.cycles p} (hx : B.Strict x) :
    B.ad w p (B.cls p x) = 0 := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hx
  rw [B.ad_eq,B.strict_constants ha hb,map_zero]

omit [CharZero k] in
theorem exp_fixed {x : B.HH p} (h : B.ad w p x = 0) (r : ℕ) (t : k) :
    B.expAt r w x t = x := by
  rw [expAt,Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Function.iterate_succ_apply,h,Function.iterate_fixed (map_zero (B.ad w p)),smul_zero]
  · simp

#print axioms exp_bracket
#print axioms exp_join
#print axioms strict_action
#print axioms exp_fixed
end HigherReconstruction.Characteristic.AlgebraBar
end
