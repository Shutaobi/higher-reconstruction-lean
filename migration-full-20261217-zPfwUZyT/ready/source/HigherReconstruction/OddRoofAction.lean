import HigherReconstruction.HHBarMonoOddMul

/-! §3.1, actual exterior/Laurent presentation. Here q is the odd unit,
u=q² the even period. The involution is NOT the total parity automorphism. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 600000

def sigma : Module.End k (Clifford k I) where
  toFun x := pair x.fst (-x.snd)
  map_add' x y := by apply Clifford.ext <;> simp [add_comm]
  map_smul' r x := by apply Clifford.ext <;> simp

@[simp] theorem sigma_fst (x : Clifford k I) : (sigma x).fst = x.fst := rfl
@[simp] theorem sigma_snd (x : Clifford k I) : (sigma x).snd = -x.snd := rfl
@[simp] theorem sigma_twice (x : Clifford k I) : sigma (sigma x) = x := by
  apply Clifford.ext <;> simp

@[simp] theorem sigma_base (x : Exterior k I) : sigma (base x) = base x := by
  apply Clifford.ext <;> simp

@[simp] theorem sigma_one : sigma (1 : Clifford k I) = 1 := by
  apply Clifford.ext <;> simp

theorem sigma_mul (x y : Clifford k I) : sigma (x*y) = sigma x * sigma y := by
  apply Clifford.ext <;> simp [fst_mul,snd_mul,add_comm]

def sigmaAut : Clifford k I ≃+* Clifford k I where
  toFun := sigma
  invFun := sigma
  left_inv := sigma_twice
  right_inv := sigma_twice
  map_add' := map_add sigma
  map_mul' := sigma_mul

@[simp] theorem sigma_Q : sigma (Q k I) = -Q k I := by
  apply Clifford.ext
  · change (0 : Exterior k I) = -0
    exact (neg_zero).symm
  · rfl

@[simp] theorem sigma_Qi : sigma (Qi k I) = -Qi k I := by
  apply Clifford.ext
  · change (0 : Exterior k I) = -0
    exact (neg_zero).symm
  · rfl

theorem sigma_grade {x : Clifford k I} {n : ℤ} (h : x ∈ grade k I n) :
    sigma x ∈ grade k I n := ⟨h.1, Submodule.neg_mem _ h.2⟩

theorem sigma_order {x : Clifford k I} {a : ℕ} (h : x ∈ exactC k I a) :
    sigma x ∈ exactC k I a := ⟨h.1, Submodule.neg_mem _ h.2⟩

theorem base_inj : Function.Injective (base : Exterior k I → Clifford k I) :=
  fun _ _ h => congrArg Clifford.fst h

theorem sigma_fixed [CharZero k] (x : Clifford k I) :
    sigma x = x ↔ x = base x.fst := by
  constructor
  · intro h
    have e : -x.snd = x.snd := congrArg Clifford.snd h
    exact Clifford.ext rfl ((neg_eq_self k _).mp e)
  · intro h
    exact (congrArg sigma h).trans ((sigma_base x.fst).trans h.symm)

theorem fixed_image [CharZero k] (x : Clifford k I) :
    sigma x = x ↔ ∃ z, base z = x := by
  constructor
  · intro h
    exact ⟨x.fst, ((sigma_fixed _).mp h).symm⟩
  · rintro ⟨z,rfl⟩
    exact sigma_base _

theorem sigma_side [CharZero k] (j : ℤ) (a : Exterior k I) :
    sigma (side j a) = koszulSign k j • side j a := by
  rcases parity_cases j with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [side_even, show koszulSign k (2*n) = 1 by simp [koszulSign], one_smul]
    apply Clifford.ext <;> simp
  · rw [side_odd, ← neg_sign, show koszulSign k (2*n) = 1 by simp [koszulSign], neg_one_smul]
    apply Clifford.ext
    · change (0 : Exterior k I) = -0
      exact (neg_zero).symm
    · rfl

theorem exterior_sign [CharZero k] {a : ℕ} {x : Exterior k I} (hx : x ∈ exactX k I a) :
    KoszulWick.sign x = koszulSign k a • x := by
  refine exact_induction (fun z => KoszulWick.sign z = koszulSign k a • z) hx ?_ ?_ ?_ ?_
  · intro w e; rw [← e]; exact sign_word _
  · dsimp only; rw [map_zero,smul_zero]
  · intro y z hy hz; rw [map_add,hy,hz,smul_add]
  · intro r y hy; rw [map_smul,hy,smul_comm]

theorem internal_sign {n : ℤ} {x : Exterior k I} (hx : x ∈ piece k I n) :
    KoszulWick.sign x = koszulSign k n • x := by
  refine Characteristic.K.HExt.induction
    (fun m z => KoszulWick.sign z = koszulSign k m • z) ?_ ?_ ?_ hx
  · intro m a ha
    by_cases e : 2*(m/2) = m
    · rw [AlgHom.commutes,show koszulSign k m = 1 by rw [← e]; simp [koszulSign],one_smul]
    · rw [ha.odd_zero e,map_zero,map_zero,smul_zero]
  · intro m y z hy hz; rw [map_add,hy,hz,smul_add]
  · intro m i z hz
    rw [map_mul,theta,CliffordAlgebra.involute_ι,hz,neg_mul,mul_smul_comm,← neg_smul,
      neg_sign,sub_add_cancel]

theorem even_sign [CharZero k] {n : ℤ} {a : ℕ} {x : Exterior k I}
    (hx : x ∈ piece k I n) (gx : x ∈ exactX k I a) : koszulSign k (n-a) • x = x := by
  rw [show n-(a:ℤ) = n+a+2*(-a:ℤ) by ring, sign_even, koszulSign_add, mul_smul,
    ← exterior_sign gx, internal_sign hx, sign_smul_involutive]

theorem sigma_bigrade [CharZero k] {n : ℤ} {a : ℕ} {x : Clifford k I}
    (hx : x ∈ grade k I n) (gx : x ∈ exactC k I a) :
    sigma x = koszulSign k (n-a) • x := by
  apply Clifford.ext
  · exact (even_sign hx.1 gx.1).symm
  · rw [sigma_snd,snd_smul,show n-(a:ℤ) = n-1-a+1 by omega, ← neg_sign,neg_smul,
      even_sign hx.2 gx.2]

/-- The twist by the odd unit realises total parity times the involution.
This formula also tests nonzero exterior coefficients, not just scalars. -/
theorem transport {n : ℤ} {x : Clifford k I} (h : x ∈ grade k I n) :
    Q k I * x = koszulSign k n • (sigma x * Q k I) := by
  apply Clifford.ext
  · simp only [fst_mul,Q,fst_pair,snd_pair,fst_smul,sigma_fst,sigma_snd,zero_mul,
      one_mul,mul_zero,zero_add,map_one,mul_one]
    rw [internal_sign h.2, show koszulSign k (n-1) = -koszulSign k n by
      rw [neg_sign,show n+1=n-1+2*1 by omega,sign_even],neg_smul,smul_neg,smul_neg,smul_neg]
    rw [smul_comm]
  · simp [snd_mul,Q,internal_sign h.1]

#print axioms sigmaAut
#print axioms fixed_image
#print axioms sigma_side
#print axioms sigma_bigrade
#print axioms transport
end HigherReconstruction.OddRoof
