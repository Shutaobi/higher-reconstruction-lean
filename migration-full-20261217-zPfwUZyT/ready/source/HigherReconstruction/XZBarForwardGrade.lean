import HigherReconstruction.XZBarForward

/-!
# The forward comparison preserves degree; the composite preserves arity
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

theorem gr_Aop {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i+1) (Aop v) := (gr_ol 1 hv).sub (gr_ort 1 hv)

theorem gr_columnP (n : ℕ) : Gr outerDeg 0 (columnP (k := k) n) := gr_inner (gr_p _)
theorem gr_columnH (n : ℕ) : Gr outerDeg 1 (columnH (k := k) n) := gr_inner (gr_h _)
theorem gr_AP (n : ℕ) : Gr outerDeg 1 (AP (k := k) n) := gr_Aop (gr_columnP _)
theorem gr_AH (n : ℕ) : Gr outerDeg 2 (AH (k := k) n) := gr_Aop (gr_columnH _)

theorem gr_Lev {X : ℕ → Outer k} {i : ℤ} (r : ℤ) (hX : ∀ n, Gr outerDeg i (X n)) (v : W k) :
    Gr outerDeg (r+i) (Lev r X v) := by
  induction v using induction_W with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | base n q =>
    rw [Lev_mon,comb,show r+i=i+(r-2*q)+2*q by omega]
    exact gr_ol _ (gr_ort _ (hX _))

theorem gr_J (j : ℤ) (x : P k) : Gr outerDeg j (J j x) := by
  rw [J_apply]
  apply Gr.add;apply Gr.add;apply Gr.add
  · simpa using gr_Lev j gr_columnP x.1
  · simpa using gr_Lev (j-1) gr_AP x.2.1
  · simpa using gr_Lev (j-1) gr_columnH x.2.2.1
  · simpa using gr_Lev (j-2) gr_AH x.2.2.2

theorem clean_columnP (n : ℕ) : Clean n (columnP (k := k) n) := by
  rw [columnP,p,inner_cell]
  exact .basis _ _ _ (by simp [run]) (by simp [run])
theorem clean_columnH (n : ℕ) : Clean (n+1) (columnH (k := k) n) := by
  rw [columnH,h,map_sum]
  have haux (t : Finset (ℕ × ℕ)) (ht : ∀ x ∈ t, x.1+x.2=n) :
      Clean (n+1) (∑ x ∈ t, inner (atom (k := k) (ins x.1 x.2))) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | insert x s hx ih =>
      rw [Finset.sum_insert hx,inner_cell]
      have h := ht x (Finset.mem_insert_self _ _)
      apply Clean.add
      · exact .basis _ _ _ (normalized _ _).2.1 (by simp [ins,run];omega)
      · exact ih (fun y hy => ht y (Finset.mem_insert_of_mem hy))
  exact haux _ (fun x hx => Finset.mem_antidiagonal.mp hx)

theorem clean_AH (n : ℕ) : Clean (n+1) (AH (k := k) n) :=
  (clean_ol 1 (clean_columnH n)).sub (clean_ort 1 (clean_columnH n))

theorem clean_Lev {X : ℕ → Outer k} {n t : ℕ} (r : ℤ)
    (hX : Clean t (X n)) (v : Laurent k) : Clean t (Lev r X (single n v)) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [single_zero,map_zero];exact .zero
  | add _ _ h h' => rw [single_add,map_add]; exact .add h h'
  | single q c =>
    have he : single n (single q c) = c • mon n q := by simp [mon,smul_single]
    rw [he,map_smul,Lev_mon]
    exact .smul _ (clean_ol _ (clean_ort _ hX))

theorem clean_J_back (j : ℤ) (w : List ℤ) : Clean w.length (J j (back (k := k) w)) := by
  cases w with
  | nil =>
    simp only [back,genP,J_apply,map_zero,add_zero]
    exact clean_Lev j (clean_columnP 0) _
  | cons a w =>
    rw [back,map_smul,List.length_cons]
    apply Clean.smul
    by_cases ha : a%2=0
    · simp only [M,if_pos ha,J_apply,map_zero,zero_add,add_zero]
      exact clean_Lev _ (clean_columnH _) _
    · simp only [M,if_neg ha,J_apply,map_zero,add_zero,map_neg]
      apply Clean.add; apply Clean.add
      · exact clean_Lev _ (clean_columnP _) _
      · simpa using (clean_Lev (j-1) (clean_columnH (k := k) w.length)
          (gapL (a/2))).smul (-1)
      · simpa using (clean_Lev (j-2) (clean_AH (k := k) w.length)
          (gapL (a/2))).smul (-1)

#print axioms gr_J
#print axioms clean_J_back
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
