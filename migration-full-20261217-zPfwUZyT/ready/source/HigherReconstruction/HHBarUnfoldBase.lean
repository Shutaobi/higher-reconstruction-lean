import HigherReconstruction.HHBarMap
import HigherReconstruction.BarDesuspension
import Mathlib.Data.Int.ModEq
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-!
## §3.1. Suspended, unmarked parity arrays: Laurent and Clifford unfolding

The second label means u^j in the even case and q^j in the odd case.
If |sa| = g a and |sb| = h b, the ordinary Taylor degree is
1−arity (δ=0), or 2−arity for an operation (δ=1).
No bounds on arity or the set of basis labels are imposed.
-/

def step : Bool → ℤ
  | false => 2
  | true => 1

def wt (d : Bool) (g : A → ℤ) (x : A × ℤ) := g x.1 + step d * x.2

def origin (g : A → ℤ) (w : List (A × ℤ)) := degree g (w.map Prod.fst)

def charge (d : Bool) (w : List (A × ℤ)) := step d * (w.map Prod.snd).sum

@[simp] theorem origin_append (g : A → ℤ) (v w : List (A × ℤ)) :
    origin g (v ++ w) = origin g v + origin g w := by simp [origin]

@[simp] theorem charge_append (d : Bool) (v w : List (A × ℤ)) :
    charge d (v ++ w) = charge d v + charge d w := by
  simp [charge, mul_add]

theorem degree_wt (d : Bool) (g : A → ℤ) (w : List (A × ℤ)) :
    degree (wt d g) w = origin g w + charge d w := by
  induction w with
  | nil => simp [origin, charge, degree]
  | cons x w ih =>
    change wt d g x + degree (wt d g) w =
      g x.1 + origin g w + step d * (x.2 + (w.map Prod.snd).sum)
    rw [ih, wt, mul_add]
    unfold charge
    abel

/-- The odd period on one input moves across all later suspended letters. -/
def cross (d : Bool) (g : A → ℤ) : List (A × ℤ) → ℤ
  | [] => 0
  | x::w => step d * x.2 * origin g w + cross d g w

theorem cross_append (d : Bool) (g : A → ℤ) (l r : List (A × ℤ)) :
    cross d g (l ++ r) = cross d g l + cross d g r + charge d l * origin g r := by
  induction l with
  | nil => simp [cross, charge]
  | cons x l ih =>
    rw [List.cons_append, cross, ih, origin_append, cross]
    simp only [charge, List.map_cons, List.sum_cons]
    ring

theorem cross_one (d : Bool) (g : A → ℤ) (x : A × ℤ) :
    cross d g [x] = 0 := by simp [cross, origin, degree]

theorem sign_congr (e : p ≡ q [ZMOD 2]) :
    koszulSign k p = koszulSign k q := by
  unfold koszulSign
  rw [show p % 2 = q % 2 from e]

theorem even_sign (g : A → ℤ) (w : List (A × ℤ)) :
    koszulSign k (cross false g w) = 1 := by
  induction w with
  | nil => exact sign_zero
  | cons x w ih =>
    rw [cross, step, mul_assoc, add_comm, sign_even, ih]

/-- Parity degree δ is all that the source arrays need. -/
def Parity (g : A → ℤ) (h : B → ℤ) (δ : ℤ) (f : List A → Letters k B) : Prop :=
  ∀ w, ∀ b ∈ (f w).support, h b ≡ degree g w + δ [ZMOD 2]

def forget : Letters k (A × ℤ) →ₗ[k] Letters k A := Finsupp.lmapDomain k k Prod.fst

def move (d : Bool) (h : B → ℤ) (n : ℤ) : Letters k B →ₗ[k] Letters k (B × ℤ) :=
  Finsupp.lmapDomain k k fun b => (b, (n - h b) / step d)

@[simp] theorem forget_single (x : A × ℤ) (r : k) :
    forget (Finsupp.single x r) = Finsupp.single x.1 r := Finsupp.mapDomain_single

@[simp] theorem move_single (d : Bool) (h : B → ℤ) (n : ℤ) (b : B) (r : k) :
    move d h n (Finsupp.single b r) =
    Finsupp.single (b, (n - h b) / step d) r := Finsupp.mapDomain_single

@[simp] theorem forget_move (d : Bool) (h : B → ℤ) (n : ℤ) (x : Letters k B) :
    forget (move d h n x) = x := by
  have eq : (forget (k:=k)).comp (move d h n) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro b r
    simp
  exact LinearMap.congr_fun eq x

theorem move_forget (d : Bool) (h : B → ℤ) (n : ℤ) {x : Letters k (B × ℤ)}
    (hx : ∀ a ∈ x.support, wt d h a = n) : move d h n (forget x) = x := by
  conv_lhs => rw [← Finsupp.sum_single x, map_finsuppSum, map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single x]
  apply Finsupp.sum_congr
  rintro ⟨a,j⟩ ha
  have e := hx _ ha
  change h a + step d * j = n at e
  rw [forget_single, move_single]
  have ej : (n - h a) / step d = j := by
    cases d <;> simp only [step] at * <;> omega
  rw [ej]

theorem forget_inj (d : Bool) (h : B → ℤ) (n : ℤ) {x y : Letters k (B × ℤ)}
    (hx : ∀ a ∈ x.support, wt d h a = n) (hy : ∀ a ∈ y.support, wt d h a = n)
    (e : forget x = forget y) : x = y := by
  rw [← move_forget d h n hx, e, move_forget d h n hy]

/-- Suspended coefficients, extended over k[u,u⁻¹] or its odd Clifford factor.
The degree shift δ is 0 on a morphism and 1 on a structure operation. -/
def lift (d : Bool) (g : A → ℤ) (h : B → ℤ) (δ : ℤ) (f : List A → Letters k B)
    (w : List (A × ℤ)) : Letters k (B × ℤ) :=
  koszulSign k (cross d g w) • move d h (degree (wt d g) w + δ) (f (w.map Prod.fst))

@[simp] theorem forget_lift (d : Bool) (g : A → ℤ) (h : B → ℤ) (δ : ℤ)
    (f : List A → Letters k B) (w : List (A × ℤ)) :
    forget (lift d g h δ f w) = koszulSign k (cross d g w) • f (w.map Prod.fst) := by
  rw [lift, map_smul, forget_move]

variable {δ : ℤ} {f : List A → Letters k B}

theorem Parity.support (hf : Parity g h δ f) (d : Bool) (w : List (A × ℤ))
    (x : B × ℤ) (hx : x ∈ (lift d g h δ f w).support) :
    wt d h x = degree (wt d g) w + δ ∧ h x.1 ≡ origin g w + δ [ZMOD 2] ∧
      step d * x.2 ≡ charge d w [ZMOD 2] := by
  classical
  unfold lift move at hx
  rw [Finsupp.lmapDomain_apply] at hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul hx))
  have he : h b ≡ origin g w + δ [ZMOD 2] := hf _ b hb
  rw [degree_wt]
  refine ⟨?_, he, ?_⟩ <;>
    change _ <;> cases d <;>
    simp only [wt, step, charge, Int.ModEq] at he ⊢ <;> omega

theorem Parity.grade (hf : Parity g h 0 f) (d : Bool) : Graded (wt d g) (wt d h) (lift d g h 0 f) :=
  fun w _ x hx => by simpa using (hf.support d w x hx).1

#print axioms Parity.support
#print axioms forget_inj
end HigherReconstruction.Characteristic.Unfold
