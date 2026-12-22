import HigherReconstruction.AbsoluteOddResolution
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Unrestricted graded Hom from the absolute diagonal

Use families of linear maps Pʲ → A^(j+t), for all integer j. We impose
equivariance under u,s,e,a, with the Koszul sign for odd actions.
No support bound is imposed on the functional on the sum of cells.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp
universe u
variable {k : Type u} [Field k]

abbrev Family (k : Type u) [Field k] := ℤ → P k →ₗ[k] k
def sgn (k : Type u) [Field k] (t : ℤ) : k := if t%2 = 0 then 1 else -1

structure Equivariant (t : ℤ) (f : Family k) : Prop where
  uAct (j : ℤ) : f (j+2) = f j
  sAct (j : ℤ) (x : P k) : f j (shiftS x) = f j x
  eAct (j : ℤ) (x : P k) : f (j+1) (shiftE j x) =
    if (j+t)%2 = 0 then sgn k t * f j x else 0
  aAct (j : ℤ) (x : P k) : f (j+1) (shiftA j x) = 0

def cochains (k : Type u) [Field k] (t : ℤ) : Submodule k (Family k) where
  carrier := {f | Equivariant t f}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' {f g} hf hg := by
    change Equivariant _ _ at hf hg
    constructor
    · intro j; simp [hf.uAct,hg.uAct]
    · intro j x; simp [hf.sAct,hg.sAct]
    · intro j x; simp [hf.eAct,hg.eAct,mul_add]; split <;> simp
    · intro j x; simp [hf.aAct,hg.aAct]
  smul_mem' c f hf := by
    change Equivariant _ _ at hf
    constructor
    · intro j; simp [hf.uAct]
    · intro j x; simp [hf.sAct]
    · intro j x; simp [hf.eAct]; split <;> simp [mul_left_comm]
    · intro j x; simp [hf.aAct]

theorem equivariant {t : ℤ} (f : cochains k t) : Equivariant t f.val := f.property

theorem annihilate_A {t : ℤ} (f : cochains k t) (j : ℤ) (x : P k) :
    f.val j (shiftA₀ x) = 0 := by
  have h := (equivariant f).aAct (j-1) x
  rw [sub_add_cancel,shiftA] at h
  split at h <;> simpa using h

theorem annihilate_S {t : ℤ} (f : cochains k t) (j : ℤ) (x : P k) :
    f.val j (x - shiftS x) = 0 := by simp [(equivariant f).sAct]

theorem split_d (x : P k) : d₀ x =
    ((x.2.2.1,x.2.2.2,0,0) - shiftS (x.2.2.1,x.2.2.2,0,0)) +
    shiftA₀ (lower k x.1,0,lower k x.2.2.1,0) := by
  simp [d₀_apply,shiftS_apply,shiftA₀_apply,B_eq]
  abel

theorem annihilate_d {t : ℤ} (f : cochains k t) (j i : ℤ) (x : P k) :
    f.val j (d i x) = 0 := by
  have hh : f.val j (d₀ x) = 0 := by
    rw [split_d,map_add,annihilate_S,annihilate_A,add_zero]
  unfold d; split <;> simp [hh]

/-- Actual Hom differential: d_target = 0. The codomain Hom is in degree t+1. -/
def homD (t : ℤ) : cochains k t →ₗ[k] cochains k (t+1) where
  toFun f := ⟨fun j => (-sgn k t) • ((f.val (j+1)).comp (d j)), by
    have hz : (fun j => (-sgn k t) • ((f.val (j+1)).comp (d j))) = (0 : Family k) := by
      funext j
      apply LinearMap.ext; intro x
      simp [annihilate_d]
    rw [hz]
    exact Submodule.zero_mem _⟩
  map_add' f g := by
    apply Subtype.ext; funext j
    apply LinearMap.ext; intro x
    simp [mul_add]
  map_smul' c f := by
    apply Subtype.ext; funext j
    apply LinearMap.ext; intro x
    simp [mul_left_comm]

theorem homD_zero (t : ℤ) : homD (k := k) t = 0 := by
  apply LinearMap.ext; intro f
  apply Subtype.ext; funext j
  apply LinearMap.ext; intro x
  change (-sgn k t) • f.val (j+1) (d j x) = (0 : k)
  simp [annihilate_d]

theorem periodic_reduce {α : Type*} (f : ℤ → α) (h : ∀ j, f (j+2) = f j) (j : ℤ) :
    f j = f (j%2) := by
  suffices he : ∀ q : ℤ, f (j%2 + 2*q) = f (j%2) by
    simpa only [Int.emod_add_mul_ediv] using he (j/2)
  intro q
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show j % 2 + 2 * ((n:ℤ)+1) = j % 2 + 2 * n + 2 by omega,h,ih]
  | pred n ih =>
    rw [← h (j%2 + 2*(-(n:ℤ)-1)), show j%2 + 2*(-(n:ℤ)-1)+2 = j%2+2*(-n:ℤ) by omega,ih]

theorem p_transport (f : cochains k 0) (x : W k) :
    f.val 1 (x,0,0,0) = f.val 0 (x,0,0,0) := by
  simpa [shiftE_apply,sgn] using (equivariant f).eAct 0 (x,0,0,0)

theorem eta_even (f : cochains k 0) (x : W k) : f.val 0 (0,0,x,0) = 0 := by
  have h := (equivariant f).eAct 1 (0,0,x,0)
  rw [show (1:ℤ)+1 = 0+2 by decide, (equivariant f).uAct] at h
  simpa [shiftE_apply] using h

theorem p_reduce (f : cochains k 0) (j : ℤ) (x : W k) :
    f.val j (x,0,0,0) = f.val 0 (x,0,0,0) := by
  rw [periodic_reduce f.val (equivariant f).uAct j]
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with h|h
  · rw [h]
  · rw [h,p_transport]

theorem eta_reduce (f : cochains k 0) (j : ℤ) (x : W k) :
    f.val j (0,0,x,0) = if j%2=0 then 0 else f.val 1 (0,0,x,0) := by
  rw [periodic_reduce f.val (equivariant f).uAct j]
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with h|h
  · simp [h,eta_even]
  · simp [h]

def vp : W k →ₗ[k] P k := LinearMap.inl _ _ _
def vh : W k →ₗ[k] P k :=
  (LinearMap.inr _ _ _).comp ((LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _))
theorem vp_apply (x : W k) : vp x = (x,0,0,0) := rfl
theorem vh_apply (x : W k) : vh x = (0,0,x,0) := rfl

theorem specialize_functional (g : W k →ₗ[k] k) (hg : ∀ w, g (S w) = g w) (x : W k) :
    g x = Finsupp.linearCombination k (fun n => g (cell n)) (specialize x) := by
  obtain ⟨v,hv⟩ := B_decomposition x
  have h : g x = g (include0 (specialize x)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← hv, B_eq, map_sub, hg, sub_self]
  rw [h]
  generalize specialize x = z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add, h, h']
  | single n c =>
    have he : include0 (single n c) = c • cell n := by
      have hi : include0 (single n c) = single n (single 0 c) :=
        Finsupp.mapRange_single (hf := map_zero (lsingle (R := k) (0 : ℤ)))
      simp [hi,cell,smul_single]
    rw [he,map_smul,linearCombination_single]

def evalPS (a : PowerSeries k) : W k →ₗ[k] k :=
  (Finsupp.linearCombination k (fun n => PowerSeries.coeff n a)).comp specialize

theorem evalPS_apply (a : PowerSeries k) (w : W k) :
    evalPS a w = Finsupp.linearCombination k (fun n => PowerSeries.coeff n a)
      (specialize w) := rfl

@[simp] theorem evalPS_cell (a : PowerSeries k) (n : ℕ) :
    evalPS a (cell n) = PowerSeries.coeff n a := by
  have h : specialize (cell (k := k) n) = single n 1 := by
    have he : specialize (cell (k := k) n) = single n (atOne (single 0 1)) :=
      Finsupp.mapRange_single (hf := map_zero atOne)
    simp [he]
  simp [evalPS_apply,h]

@[simp] theorem evalPS_S (a : PowerSeries k) (w : W k) : evalPS a (S w) = evalPS a w :=
  by simp [evalPS_apply]

def readPS (f : cochains k 0) : PowerSeries k × PowerSeries k :=
  (PowerSeries.mk fun n => f.val 0 (genP n), PowerSeries.mk fun n => f.val 1 (genH n))

theorem p_expansion (f : cochains k 0) (x : W k) :
    f.val 0 (x,0,0,0) = evalPS (readPS f).1 x := by
  have h : ∀ w, (f.val 0).comp vp (S w) = (f.val 0).comp vp w := by
    intro w; simpa [vp_apply,shiftS_apply] using (equivariant f).sAct 0 (vp w)
  simpa [evalPS_apply, readPS, vp_apply,genP] using
    specialize_functional ((f.val 0).comp vp) h x

theorem eta_expansion (f : cochains k 0) (x : W k) :
    f.val 1 (0,0,x,0) = evalPS (readPS f).2 x := by
  have h : ∀ w, (f.val 1).comp vh (S w) = (f.val 1).comp vh w := by
    intro w; simpa [vh_apply,shiftS_apply] using (equivariant f).sAct 1 (vh w)
  simpa [evalPS_apply, readPS, vh_apply,genH] using
    specialize_functional ((f.val 1).comp vh) h x

theorem expansion (f : cochains k 0) (j : ℤ) (x : P k) :
    f.val j x = evalPS (readPS f).1 x.1 +
      if j%2 = 0 then 0 else evalPS (readPS f).2 x.2.2.1 := by
  have h : (x.1,0,0,0) + (0,0,x.2.2.1,0) + shiftA₀ (x.2.1,0,-x.2.2.2,0) = x := by
    simp [shiftA₀_apply]
  calc
    f.val j x = f.val j ((x.1,0,0,0) + (0,0,x.2.2.1,0) +
        shiftA₀ (x.2.1,0,-x.2.2.2,0)) := congrArg (f.val j) h.symm
    _ = _ := by rw [map_add, map_add, annihilate_A, add_zero, p_reduce, eta_reduce,
        p_expansion, eta_expansion]

def writePS (a b : PowerSeries k) : cochains k 0 :=
  ⟨fun j => ((evalPS a).comp (LinearMap.fst _ _ _)) +
    (if j%2 = 0 then 0 else ((evalPS b).comp
      ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))))), by
    constructor
    · intro j; simp
    · intro j x; by_cases h : j%2 = 0 <;> simp [h,shiftS_apply]
    · intro j x; by_cases h : j%2 = 0 <;>
        simp [h,parity_next,shiftE_apply,sgn]
    · intro j x; by_cases h : j%2 = 0 <;>
        simp [h,parity_next,shiftA,shiftA₀_apply]⟩

theorem writePS_apply (a b : PowerSeries k) (j : ℤ) (x : P k) :
    (writePS a b).val j x = evalPS a x.1 + if j%2 = 0 then 0 else evalPS b x.2.2.1 := by
  by_cases h : j%2 = 0 <;> simp [writePS,h]

@[simp] theorem write_read (f : cochains k 0) : writePS (readPS f).1 (readPS f).2 = f := by
  apply Subtype.ext; funext j; apply LinearMap.ext; intro x
  rw [writePS_apply, ← expansion]

@[simp] theorem read_write (a b : PowerSeries k) : readPS (writePS a b) = (a,b) := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;>
    simp [readPS,writePS_apply,genP,genH]

def absoluteCochainsEquiv (k : Type u) [Field k] :
    cochains k 0 ≃ₗ[k] (PowerSeries k × PowerSeries k) where
  toFun := readPS
  invFun z := writePS z.1 z.2
  left_inv f := write_read f
  right_inv z := read_write z.1 z.2
  map_add' f g := by
    apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;> simp [readPS]
  map_smul' c f := by
    apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;>
      simp [readPS]

#print axioms homD_zero
#print axioms expansion
#print axioms absoluteCochainsEquiv

end HigherReconstruction.AbsoluteFixture
