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

/-! The lifted operation in the square case is the signed, balanced extension
of the ordinary Laurent lift: the latter uses labels q^{2j}, and odd powers
are commuted through the suspended arguments to the right. -/

variable {δ : ℤ} {f : List A → Letters k B}

theorem double_move {v : Letters k B} (h : B → ℤ) (n : ℤ)
    (hv : ∀ b ∈ v.support, h b ≡ n [ZMOD 2]) :
    double (move false h n v) = move true h n v := by
  conv_lhs => rw [← Finsupp.sum_single v, map_finsuppSum, map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single v, map_finsuppSum]
  apply Finsupp.sum_congr
  intro b hb
  have e := hv b hb
  have eq : 2*((n-h b)/2) = (n-h b)/1 := by
    unfold Int.ModEq at e
    omega
  simp only [move_single, double_single, step, eq]

/-- The formula on the plain inputs, followed by the actual Clifford twisting
on every tensor factor. No formal-integrality or finiteness premise is needed. -/
theorem Parity.clifford (hf : Parity g h δ f) (w : List (A × ℤ)) :
    lift true g h δ f w =
      koszulSign k (cross true g w) • shift (w.map Prod.snd).sum
        (double (lift false g h δ f (plain (w.map Prod.fst)))) := by
  rw [lift_plain, double_move _ _ (hf _), lift, degree_wt, add_right_comm, charge, shift_move]
  rfl

def twiceInput (w : List (A × ℤ)) := w.map fun x => (x.1,2*x.2)

theorem twice_sign (g : A → ℤ) (w : List (A × ℤ)) :
    koszulSign k (cross true g (twiceInput w)) = 1 := by
  induction w with
  | nil => exact sign_zero
  | cons x w ih =>
    change koszulSign k (cross true g ((x.1,2*x.2)::twiceInput w)) = 1
    rw [cross, step, one_mul, mul_assoc, add_comm, sign_even, ih]

theorem double_shift (x : Letters k (B × ℤ)) (j : ℤ) :
    double (shift j x) = shift (2*j) (double x) := by
  have e : double.comp (shift j) = (shift (2*j)).comp (double (k:=k) (B:=B)) := by
    apply Finsupp.lhom_ext
    intro b t
    simp [mul_add]
  exact LinearMap.congr_fun e x

theorem Parity.restrict (hf : Parity g h δ f) (w : List (A × ℤ)) :
    lift true g h δ f (twiceInput w) = double (lift false g h δ f w) := by
  have e : ((twiceInput w).map Prod.snd).sum = 2*(w.map Prod.snd).sum := by
    induction w with
    | nil => simp [twiceInput]
    | cons a w ih =>
      change 2*a.2 + ((twiceInput w).map Prod.snd).sum = 2*(a.2 + (w.map Prod.snd).sum)
      rw [ih, mul_add]
  rw [hf.clifford, twice_sign, one_smul, e, lift_even g h δ f w, double_shift]
  simp [twiceInput, Function.comp_def]

/-- Balancing over u=q² in an arbitrary slot, even with other odd factors
present. No sign is lost from their crossings. -/
theorem Parity.odd_slot (hf : Parity g h δ f) (l r : List (A × ℤ)) (a : A) (i j : ℤ) :
    lift true g h δ f (l ++ (a,i+2*j)::r) =
      shift (2*j) (lift true g h δ f (l ++ (a,i)::r)) := by
  have e : cross true g (l ++ (a,i+2*j)::r) =
      cross true g (l ++ (a,i)::r) + 2*(j*origin g r) := by
    rw [cross_append, cross_append, cross, cross]
    have eo : origin g ((a,i+2*j)::r) = origin g ((a,i)::r) := rfl
    rw [eo, step]; ring
  rw [hf.clifford, hf.clifford (l ++ (a,i)::r), e, sign_even, map_smul, shift_join]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rw [show (l.map Prod.snd).sum + (i+2*j+(r.map Prod.snd).sum) =
    (l.map Prod.snd).sum + (i+(r.map Prod.snd).sum) + 2*j by omega]

#print axioms Parity.clifford
#print axioms Parity.restrict
#print axioms Parity.odd_slot
end HigherReconstruction.Characteristic.Unfold
