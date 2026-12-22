import HigherReconstruction.D5Formal
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The scalar polynomial part of the ordinary degree 2/3 comparison
(Dec 15 manuscript lines 4113–4118). The substitution jet identities
are inputs; no field is assumed algebraically closed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.OrdinaryLeading
open MvPolynomial (X C eval eval₂Hom)
open V
variable {K : Type*} [CommRing K] [IsDomain K]
abbrev Poly4 (K : Type*) [CommRing K] := MvPolynomial V K

def axis (i : V) : V → K := fun j => if j = i then 1 else 0

def lin3 (a : V → K) : Poly4 K := C (a t)*X t + C (a y)*X y + C (a z)*X z

def lin4 (a : V → K) : Poly4 K := lin3 a + C (a x)*X x

omit [IsDomain K] in
theorem eval_lin3 (a : V → K) (i : V) (hi : i ≠ x) :
    eval (axis i) (lin3 a) = a i := by
  cases i <;> simp [lin3, axis] at *

omit [IsDomain K] in
theorem eval_lin4 (a : V → K) (i : V) :
    eval (axis i) (lin4 a) = a i := by
  cases i <;> simp [lin4, lin3, axis]

theorem square_constraints {u : K} (hu : u ≠ 0) {a : V → K}
    (eqn : C u * lin4 a ^ 2 = X x ^ 2) :
    a t = 0 ∧ a y = 0 ∧ a z = 0 ∧ a x ≠ 0 := by
  have he (i : V) := congrArg (eval (axis i : V → K)) eqn
  simp only [map_mul,map_pow,MvPolynomial.eval_C,eval_lin4,MvPolynomial.eval_X] at he
  have hh (i : V) (hi : i ≠ x) : a i = 0 := by
    have hh' : u * a i ^ 2 = 0 := by
      simpa [axis, Ne.symm hi] using he i
    exact pow_eq_zero ((mul_eq_zero.mp hh').resolve_left hu)
  refine ⟨hh t (by decide), hh y (by decide), hh z (by decide), ?_⟩
  intro h
  simpa [axis,h] using he x

def killZ : Poly4 K →+* Poly4 K :=
  eval₂Hom C (fun i => if i = z then 0 else X i)

omit [IsDomain K] in
@[simp] theorem killZ_C (a : K) : killZ (C a) = C a := by simp [killZ]

omit [IsDomain K] in
@[simp] theorem killZ_Xz : killZ (X z : Poly4 K) = 0 := by simp [killZ]

omit [IsDomain K] in
@[simp] theorem killZ_Xy : killZ (X y : Poly4 K) = X y := by simp [killZ]

omit [IsDomain K] in
@[simp] theorem killZ_Xt : killZ (X t : Poly4 K) = X t := by simp [killZ]

omit [IsDomain K] in
theorem killZ_lin3 (a : V → K) :
    killZ (lin3 a) = C (a t)*X t + C (a y)*X y := by simp [lin3]

omit [IsDomain K] in
theorem lin3_eq_z {a : V → K} (h : killZ (lin3 a) = 0) :
    lin3 a = C (a z)*X z ∧ a t = 0 ∧ a y = 0 := by
  rw [killZ_lin3] at h
  have ht := congrArg (eval (axis t : V → K)) h
  have hy := congrArg (eval (axis y : V → K)) h
  simp [axis] at ht hy
  exact ⟨by simp [lin3,ht,hy],ht,hy⟩

theorem cubic_constraints {u : K} (hu : u ≠ 0) {a b : V → K}
    (eqn : C u * lin3 a * lin3 b ^ 2 = X y * X z ^ 2) :
    a t = 0 ∧ a z = 0 ∧ a y ≠ 0 ∧ b t = 0 ∧ b y = 0 ∧ b z ≠ 0 := by
  have nz : (X z : Poly4 K) ≠ 0 := MvPolynomial.X_ne_zero _
  have ny : (X y : Poly4 K) ≠ 0 := MvPolynomial.X_ne_zero _
  have nCu : (C u : Poly4 K) ≠ 0 := by simp [hu]
  have nR : (X y * X z ^ 2 : Poly4 K) ≠ 0 :=
    mul_ne_zero ny (pow_ne_zero _ nz)
  have nA : lin3 a ≠ 0 := by
    intro h
    apply nR
    rw [← eqn,h,mul_zero,zero_mul]
  have nB : lin3 b ≠ 0 := by
    intro h
    apply nR
    rw [← eqn,h]
    simp
  have proj := congrArg (killZ (K:=K)) eqn
  simp at proj
  have casesAB : killZ (lin3 a) = 0 ∨ killZ (lin3 b) = 0 := by
    rcases proj with h' | h'
    · exact Or.inl (h'.resolve_left hu)
    · exact Or.inr h'
  have bcut : killZ (lin3 b) = 0 := by
    rcases casesAB with hA | hB
    · obtain ⟨eA,_,_⟩ := lin3_eq_z hA
      have naz : a z ≠ 0 := by
        intro h
        apply nA
        rw [eA,h]
        simp
      have nCa : (C (a z) : Poly4 K) ≠ 0 := by simp [naz]
      have red : C u * C (a z) * (lin3 b)^2 = (X y * X z : Poly4 K) := by
        apply mul_right_cancel₀ nz
        calc
          _ = C u * lin3 a * lin3 b ^ 2 := by rw [eA]; ring
          _ = _ := by rw [eqn]; ring
      have p := congrArg (killZ (K:=K)) red
      simp only [map_mul,map_pow,killZ_C,killZ_Xy,killZ_Xz,mul_zero] at p
      have hb := pow_eq_zero ((mul_eq_zero.mp p).resolve_left (mul_ne_zero nCu nCa))
      have eb := (lin3_eq_z hb).1
      have red' : C u * C (a z) * C (b z)^2 * X z = (X y : Poly4 K) := by
        apply mul_right_cancel₀ nz
        calc
          _ = C u * C (a z) * lin3 b ^ 2 := by rw [eb]; ring
          _ = _ := red
      have bad := congrArg (killZ (K:=K)) red'
      simp only [map_mul,map_pow,killZ_C,killZ_Xy,killZ_Xz,mul_zero] at bad
      exact False.elim (ny bad.symm)
    · exact hB
  obtain ⟨eB,bt,by'⟩ := lin3_eq_z bcut
  have nbz : b z ≠ 0 := by
    intro h
    apply nB
    rw [eB,h]
    simp
  have r : C u * (C (b z))^2 * lin3 a = (X y : Poly4 K) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    calc
      _ = C u * lin3 a * lin3 b ^ 2 := by rw [eB]; ring
      _ = _ := eqn
  have ev (i : V) (hi : i ≠ x) : u * b z ^ 2 * a i = (axis i : V → K) y := by
    simpa only [map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X,eval_lin3 _ _ hi]
      using congrArg (eval (axis i : V → K)) r
  have nt (i : V) (hi : i ≠ x) (hy : i ≠ y) : a i = 0 := by
    have h := ev i hi
    simp only [axis, Ne.symm hy, if_false] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hu (pow_ne_zero _ nbz))
  refine ⟨nt t (by decide) (by decide),nt z (by decide) (by decide),?_,bt,by',nbz⟩
  intro h
  have hh := ev y (by decide)
  simp [axis,h] at hh

def applyRows (J : V → V → K) (v : V → K) : V → K :=
  fun i => J i t * v t + J i y * v y + J i z * v z + J i x * v x

theorem tcoeff_ne_zero {J : V → V → K}
    (hJ : Function.Injective (applyRows J)) (hy : J y t = 0) (hz : J z t = 0)
    (hx : J x t = 0) : J t t ≠ 0 := by
  intro ht
  have he : applyRows J (axis t) = applyRows J (fun _ => 0) := by
    funext i
    cases i <;> simp [applyRows, axis, ht, hy, hz, hx]
  have bad := congrFun (hJ he) t
  simp [axis] at bad

theorem ordinary_t_leading {J : V → V → K} {u : K} (hu : u ≠ 0)
    (hJ : Function.Injective (applyRows J))
    (quadratic : C u * lin4 (J x)^2 = X x^2)
    (cubic : C u * lin3 (J y) * lin3 (J z)^2 = X y * X z^2) :
    J t t ≠ 0 := by
  obtain ⟨hxt,_,_,_⟩ := square_constraints hu quadratic
  obtain ⟨hyt,_,_,hzt,_,_⟩ := cubic_constraints hu cubic
  exact tcoeff_ne_zero hJ hyt hzt hxt

end HigherReconstruction.D5Contact.Formal.OrdinaryLeading
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryLeading.square_constraints
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryLeading.cubic_constraints
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryLeading.tcoeff_ne_zero
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryLeading.ordinary_t_leading
