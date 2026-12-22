import HigherReconstruction.D5GeoSpinorPairRead

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorFiniteSpan
open CovariantChart
open SpinorRecurrence (evenPair oddPair)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local notation "S₀" => CoverSeries K
local notation "Y₀" => (coverY : S₀)
local notation "H₀" => (hSum : S₀)
local notation "C₀" => MvPowerSeries.C

/-- Finite expressions built from the actual two marked generators with
scalar operations and the original H/Y coefficients. The index tracks
the full cover weight, including the generator shift. -/
inductive Expr (ell : K) : ℕ → S₀ → Prop
  | zero (N : ℕ) : Expr ell N 0
  | left : Expr ell 3 (spinF ell)
  | right : Expr ell 5 (spinG ell)
  | mulH {N x} : Expr ell N x → Expr ell (N+6) (H₀*x)
  | mulY {N x} : Expr ell N x → Expr ell (N+4) (Y₀*x)
  | scale {N x} (c : K) : Expr ell N x → Expr ell N (C₀ c*x)
  | add {N x y} : Expr ell N x → Expr ell N y → Expr ell N (x+y)
  | sub {N x y} : Expr ell N x → Expr ell N y → Expr ell N (x-y)

private theorem mulY_pow {ell : K} {N : ℕ} {x : S₀} (hx : Expr ell N x) (k : ℕ) :
    Expr ell (N+4*k) (Y₀^k*x) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,Nat.mul_zero,Nat.add_zero]
    exact hx
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.mul_succ,←Nat.add_assoc]
    exact Expr.mulY ih

theorem even_expr (ell : K) (he : ell^2 = -1) (n : ℕ) :
    Expr ell (6*n+3) (evenPair ell n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [(SpinorRecurrence.pair_zero ell).1]
    exact Expr.left
  | one =>
    rw [(SpinorRecurrence.pair_one ell he).1]
    exact Expr.sub (Expr.mulH Expr.left) (by
      have h := Expr.scale ell (Expr.mulY (Expr.right (ell:=ell)))
      rwa [←mul_assoc] at h)
  | more n h0 h1 =>
    rw [SpinorRecurrence.even_recurrence]
    have h := mulY_pow h0 3
    have e0 : (6*n+3)+4*3 = 6*(n+2)+3 := by omega
    have e1 : (6*(n+1)+3)+6 = 6*(n+2)+3 := by omega
    rw [e0] at h
    have hh := Expr.mulH h1
    rw [e1] at hh
    exact Expr.sub hh h

theorem odd_expr (ell : K) (he : ell^2 = -1) (n : ℕ) :
    Expr ell (6*n+5) (oddPair ell n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [(SpinorRecurrence.pair_zero ell).2]
    exact Expr.right
  | one =>
    rw [(SpinorRecurrence.pair_one ell he).2]
    apply Expr.add (Expr.mulH Expr.right)
    have h := Expr.scale ell (mulY_pow (Expr.left (ell:=ell)) 2)
    rwa [←mul_assoc] at h
  | more n h0 h1 =>
    rw [SpinorRecurrence.odd_recurrence]
    have h := mulY_pow h0 3
    have e0 : (6*n+5)+4*3 = 6*(n+2)+5 := by omega
    have e1 : (6*(n+1)+5)+6 = 6*(n+2)+5 := by omega
    rw [e0] at h
    have hh := Expr.mulH h1
    rw [e1] at hh
    exact Expr.sub hh h

private theorem sum_expr {I : Type*} {ell : K} {N : ℕ}
    (s : Finset I) (f : I → S₀) (h : ∀ i ∈ s, Expr ell N (f i)) :
    Expr ell N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Expr.zero N
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Expr.add (h i (Finset.mem_insert_self i s)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable [CharZero K]

theorem finite_expr (p : MvPolynomial Bool K) (a b ell : K) (ab : a*b=1)
    (ha : a^2-a+1=0) (he : ell^2 = -1) (N : ℕ)
    (hN : MvPowerSeries.IsWeightedHomogeneous FiniteWeighted.coverWeights (p : S₀) N)
    (hr : rotation a b (p : S₀) = -(p : S₀))
    (hs : reflection (p : S₀) = C₀ ell * (p : S₀)) :
    Expr ell N (p : S₀) := by
  have hne : ell ≠ 0 := by
    intro hh
    rw [hh] at he
    norm_num at he
  have hsum := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (σ:=Bool) (R:=K))
    (SpinorDegreeSum.paired_sum p a b ell ab ha hne hr hs)
  rw [map_sum] at hsum
  change Expr ell N (MvPolynomial.coeToMvPowerSeries.ringHom p)
  rw [hsum]
  apply sum_expr
  intro d hd
  change Expr ell N (SpinorPairRead.word ell (p.coeff d) d)
  obtain ⟨n,hn,hdeg⟩ := SpinorDegreeSum.pair_degree p a b ell ab ha N hN hr hs d hd
  let k := d true / 2
  have par : d true = 2*k ∨ d true = 2*k+1 := by dsimp [k]; omega
  rcases par with h | h
  · rw [SpinorPairRead.even_word ell (p.coeff d) d k n (by omega) h]
    have hx := Expr.scale (p.coeff d) (mulY_pow (even_expr ell he n) k)
    have e : 6*n+3+4*k=N := by omega
    rwa [e] at hx
  · rw [SpinorPairRead.odd_word ell (p.coeff d) d k n (by omega) h]
    have hx := Expr.scale (p.coeff d) (mulY_pow (odd_expr ell he n) k)
    have e : 6*n+5+4*k=N := by omega
    rwa [e] at hx

#print axioms even_expr
#print axioms odd_expr
#print axioms finite_expr
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorFiniteSpan
end
