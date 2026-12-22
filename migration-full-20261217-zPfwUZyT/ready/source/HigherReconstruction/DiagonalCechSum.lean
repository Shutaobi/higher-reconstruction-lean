import HigherReconstruction.DiagonalCechColimit

/-!
# The exact sequence ⨁ Dᵣ --(1−shift)→ ⨁ Dᵣ → colim Dᵣ

The first arrow is injective degreewise by recovery of consecutive
coordinates. The kernel of the quotient map is the range of precisely
this arrow, proved via the universal property of the module direct limit.
-/

namespace HigherReconstruction.DiagonalCech.Seq
noncomputable section
open DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ] (T : Seq.{u,v} Λ)

abbrev DS (n : ℤ) := DirectSum ℕ (T.part n)

def ins (n : ℤ) (i : ℕ) : T.part n i →ₗ[Λ] T.DS n := DirectSum.lof _ _ _ i

theorem ds_induction {n : ℤ} (P : T.DS n → Prop) (x : T.DS n)
    (h0 : P 0) (hi : ∀ i y, P (T.ins n i y)) (hadd : ∀ x y, P x → P y → P (x+y)) :
    P x := DirectSum.induction_on x h0 hi hadd

def push (n : ℤ) : Module.End Λ (T.DS n) :=
  DirectSum.toModule _ _ _ fun i => (T.ins n (i+1)).comp (T.step n i (i+1) (Nat.le_succ _))

theorem push_ins (n : ℤ) (i : ℕ) (x : T.part n i) :
    T.push n (T.ins n i x) = T.ins n (i+1) ((T.move i (i+1) (Nat.le_succ _)).app n x) := by
  rw [push,ins,DirectSum.toModule_lof]
  rfl

theorem push_zero (n : ℤ) (x : T.DS n) : T.push n x 0 = 0 := by
  refine T.ds_induction (fun x => T.push n x 0 = 0) x ?_ ?_ ?_
  · dsimp only; rw [map_zero]; rfl
  · intro i y
    rw [push_ins, ins, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ ((Nat.succ_ne_zero _).symm)
  · intro x y hx hy
    rw [map_add]
    change T.push n x 0 + T.push n y 0 = 0
    rw [hx,hy,zero_add]

theorem push_succ (n : ℤ) (i : ℕ) (x : T.DS n) :
    T.push n x (i+1) = (T.move i (i+1) (Nat.le_succ _)).app n (x i) := by
  refine T.ds_induction (fun x => T.push n x (i+1) =
    (T.move i (i+1) (Nat.le_succ _)).app n (x i)) x ?_ ?_ ?_
  · dsimp only; rw [map_zero]
    exact (map_zero _).symm
  · intro j y
    rw [push_ins,ins,ins,DirectSum.lof_eq_of,DirectSum.lof_eq_of]
    by_cases h : i = j
    · subst j
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (fun he => h (Nat.succ.inj he)),
        DirectSum.of_eq_of_ne _ _ _ h,map_zero]
  · intro x y hx hy
    rw [map_add]
    change T.push n x (i+1) + T.push n y (i+1) =
      (T.move i (i+1) (Nat.le_succ _)).app n (x i + y i)
    rw [hx,hy,map_add]

def diff (n : ℤ) : Module.End Λ (T.DS n) := LinearMap.id - T.push n

theorem diff_zero (n : ℤ) (x : T.DS n) (h : T.diff n x = 0) : x = 0 := by
  have he : x = T.push n x := sub_eq_zero.mp h
  apply DirectSum.ext
  intro i
  change x i = 0
  induction i with
  | zero => rw [he,T.push_zero]
  | succ i ih =>
    rw [he,T.push_succ,ih,map_zero]

def send (n : ℤ) : T.DS n →ₗ[Λ] T.C n := DirectSum.toModule _ _ _ (T.put n)

theorem send_ins (n : ℤ) (i : ℕ) (x : T.part n i) : T.send n (T.ins n i x) = T.put n i x := by
  rw [send,ins,DirectSum.toModule_lof]

theorem send_surj (n : ℤ) : Function.Surjective (T.send n) := by
  intro y
  obtain ⟨i,x,rfl⟩ := T.representative n y
  exact ⟨_, T.send_ins n i x⟩

theorem send_diff (n : ℤ) (x : T.DS n) : T.send n (T.diff n x) = 0 := by
  refine T.ds_induction (fun x => T.send n (T.diff n x) = 0) x ?_ ?_ ?_
  · dsimp only; rw [map_zero,map_zero]
  · intro i y
    rw [diff, LinearMap.sub_apply,LinearMap.id_apply,push_ins,map_sub,send_ins,send_ins,
      T.put_move,sub_self]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]

def coker (n : ℤ) := (LinearMap.range (T.diff n)).mkQ

theorem coker_step (n : ℤ) {i j : ℕ} (h : i ≤ j) (x : T.part n i) :
    T.coker n (T.ins n j ((T.move i j h).app n x)) = T.coker n (T.ins n i x) := by
  induction j, h using Nat.le_induction with
  | base => rw [T.refl]
  | succ j hij ih =>
    rw [← ih, ← T.trans i j (j+1) hij (Nat.le_succ _), ← T.push_ins]
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

theorem send_kernel (n : ℤ) (x : T.DS n) (hx : T.send n x = 0) : ∃ y, T.diff n y = x := by
  let q := Module.DirectLimit.lift Λ ℕ (T.part n) (T.step n)
    (fun i => (T.coker n).comp (T.ins n i)) (fun _ _ h y => T.coker_step n h y)
  have hq : q (T.send n x) = T.coker n x := by
    refine T.ds_induction (fun x => q (T.send n x) = T.coker n x) x ?_ ?_ ?_
    · dsimp only; rw [map_zero,map_zero,map_zero]
    · intro i y
      rw [send_ins,put]
      unfold q
      rw [Module.DirectLimit.lift_of]
      rfl
    · intro x y hx hy
      rw [map_add,map_add,map_add,hx,hy]
  have he : T.coker n x = 0 := by rw [← hq,hx,map_zero]
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (T.diff n))).mp he

#print axioms diff_zero
#print axioms send_kernel

end
end HigherReconstruction.DiagonalCech.Seq

