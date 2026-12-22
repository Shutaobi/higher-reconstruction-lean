import HigherReconstruction.HHBarUnfoldBase
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Ordinary Laurent multiplication by u^j is translation by j on the label
in the even branch, and by 2j in the odd branch. These are linear maps on the
actual finitely supported arrays (not just an arithmetic degree calculation). -/

def shift (j : ℤ) : Letters k (B × ℤ) →ₗ[k] Letters k (B × ℤ) :=
  Finsupp.lmapDomain k k fun b => (b.1,b.2+j)

def double : Letters k (B × ℤ) →ₗ[k] Letters k (B × ℤ) :=
  Finsupp.lmapDomain k k fun b => (b.1,2*b.2)

def plain (v : List A) := v.map fun a => (a,(0:ℤ))

@[simp] theorem shift_single (j : ℤ) (b : B × ℤ) (r : k) :
    shift j (Finsupp.single b r) = Finsupp.single (b.1,b.2+j) r := Finsupp.mapDomain_single

@[simp] theorem double_single (b : B × ℤ) (r : k) :
    double (Finsupp.single b r) = Finsupp.single (b.1,2*b.2) r := Finsupp.mapDomain_single

@[simp] theorem shift_zero (x : Letters k (B × ℤ)) : shift 0 x = x := by
  have e : shift 0 = (LinearMap.id : Letters k (B × ℤ) →ₗ[k] _) := by
    apply Finsupp.lhom_ext
    intro a t
    simp
  exact LinearMap.congr_fun e x

theorem shift_join (i j : ℤ) (x : Letters k (B × ℤ)) :
    shift j (shift i x) = shift (i+j) x := by
  have e : (shift j).comp (shift i) = (shift (k:=k) (B:=B) (i+j)) := by
    apply Finsupp.lhom_ext
    intro a t
    simp [add_assoc]
  exact LinearMap.congr_fun e x

theorem shift_move (d : Bool) (h : B → ℤ) (n j : ℤ) (x : Letters k B) :
    move d h (n+step d*j) x = shift j (move d h n x) := by
  have e : move d h (n+step d*j) = (shift j).comp (move (k:=k) d h n) := by
    apply Finsupp.lhom_ext
    intro b t
    have ej : (n+step d*j-h b)/step d = (n-h b)/step d+j := by
      cases d <;> simp only [step] <;> omega
    simp [ej]
  exact LinearMap.congr_fun e x

theorem plain_fst (v : List A) : (plain v).map Prod.fst = v := by
  simp [plain, Function.comp_def]

theorem degree_plain (d : Bool) (g : A → ℤ) (v : List A) :
    degree (wt d g) (plain v) = degree g v := by
  simp [degree, plain, wt, Function.comp_def]

theorem cross_plain (d : Bool) (g : A → ℤ) (v : List A) : cross d g (plain v) = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change cross d g ((a,0)::plain v) = 0
    rw [cross, ih]
    simp

variable (g h) (δ : ℤ) (f : List A → Letters k B)

theorem lift_plain (d : Bool) (v : List A) :
    lift d g h δ f (plain v) = move d h (degree g v + δ) (f v) := by
  rw [lift, degree_plain, cross_plain, sign_zero, one_smul, plain_fst]

theorem lift_even (w : List (A × ℤ)) :
    lift false g h δ f w = shift (w.map Prod.snd).sum
      (lift false g h δ f (plain (w.map Prod.fst))) := by
  rw [lift_plain, lift, even_sign, one_smul, degree_wt,
    add_right_comm, charge, shift_move]
  rfl

/-- A Laurent power can be moved out of any slot in any arity. -/
theorem even_slot (l r : List (A × ℤ)) (a : A) (i j : ℤ) :
    lift false g h δ f (l ++ (a,i+j)::r) = shift j (lift false g h δ f (l ++ (a,i)::r)) := by
  rw [lift_even, lift_even g h δ f (l ++ (a,i)::r), shift_join]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rw [show (l.map Prod.snd).sum + (i+j+(r.map Prod.snd).sum) =
    (l.map Prod.snd).sum + (i+(r.map Prod.snd).sum) + j by omega]

/-- This is the literal exponent in unsuspended degrees.
For a morphism (δ=0) it reads (Σ|a|+1−arity−|b|)/2. -/
theorem even_formula (v : List A) :
    lift false g h δ f (plain v) =
      Finsupp.lmapDomain k k (fun b =>
        (b,((v.map (fun a => g a + 1)).sum + δ + 1 - (v.length:ℤ) - (h b + 1)) / 2)) (f v) := by
  have hv : (v.map (fun a => g a + 1)).sum = degree g v + (v.length:ℤ) := by
    induction v with
    | nil => simp [degree]
    | cons a v ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change g a + 1 + (degree g v + _) = g a + degree g v + _
      omega
  rw [lift_plain, move]
  congr 2
  funext b
  rw [hv]
  rw [show step false = 2 from rfl]
  congr 1
  omega

#print axioms lift_even
#print axioms even_slot
#print axioms even_formula
end HigherReconstruction.Characteristic.Unfold
