import HigherReconstruction.HRFormsGrade

/-! The unweighted de Rham product rule and the graded Koszul crossing
for interlaced homogeneous Lie and simplex slots in every arity. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight Finset
variable {k : Type} [Field k] {n m r : ℕ}
set_option maxHeartbeats 600000

def pre (p : Fin r → ℤ) (i : Fin r) := ∑ j, if j < i then p j else 0
def post (p : Fin r → ℤ) (i : Fin r) := ∑ j, if i < j then p j else 0
def crossing (p e : Fin r → ℤ) : ℤ := ∑ i, e i * post p i
def bump (e : Fin r → ℤ) (i : Fin r) : Fin r → ℤ := fun j => e j + if j = i then 1 else 0

theorem pre_add (p e : Fin r → ℤ) (i : Fin r) :
    pre (p+e) i = pre p i + pre e i := by
  unfold pre
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j < i <;> simp [h]

theorem pre_post (p : Fin r → ℤ) (i : Fin r) :
    pre p i + p i + post p i = ∑ j, p j := by
  have eq : p i = ∑ j, if j=i then p j else 0 := by simp
  unfold pre post
  rw [eq,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h|h|h
  · simp [h,ne_of_lt h,not_lt_of_ge h.le]
  · simp [h]
  · simp [h,ne_of_gt h,not_lt_of_ge h.le]

theorem crossing_bump (p e : Fin r → ℤ) (i : Fin r) :
    crossing p (bump e i) = crossing p e + post p i := by
  simp only [crossing,bump,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  simp

theorem degree_bump (e : Fin r → ℤ) (i : Fin r) :
    (∑ j, bump e i j) = (∑ j, e j) + 1 := by
  simp [bump,sum_add_distrib]

/-- Degree epsilon of the row contributes one global sign when interchanging
that row with the de Rham differential. The remaining exponent is the sign
for differentiating the whole ith intertwined pair, followed by the sign
for moving its form over all later Lie inputs. -/
theorem differential_crossing (p e : Fin r → ℤ) (i : Fin r) (ε : ℤ) :
    (∑ j, p j) + ε + crossing p e + pre e i =
      ε + pre (p+e) i + p i + crossing p (bump e i) := by
  rw [pre_add,crossing_bump,← pre_post p i]
  omega

theorem pre_succ (e : Fin (r+1) → ℤ) (i : Fin r) :
    pre e i.succ = e 0 + pre (fun j => e j.succ) i := by
  simp [pre,Fin.sum_univ_succ]

theorem pre_first (e : Fin (r+1) → ℤ) :
    pre e 0 = 0 := by simp [pre]

def replaceD (a : Fin r → Forms k n) (i : Fin r) : Fin r → Forms k n :=
  fun j => if j = i then d k n (a j) else a j

theorem hom_replace (a : Fin r → Forms k n) (e : Fin r → ℤ) (i : Fin r)
    (h : ∀ j, Hom (e j) (a j)) : ∀ j, Hom (bump e i j) (replaceD a i j) := by
  intro j
  by_cases eq : j = i
  · simpa [bump,replaceD,eq] using (h i).diff
  · simpa [bump,replaceD,eq] using h j

theorem prod_diff (a : Fin r → Forms k n) (e : Fin r → ℤ) (h : ∀ j, Hom (e j) (a j)) :
    d k n (List.ofFn a).prod =
      ∑ i, χ k (pre e i) • (List.ofFn (replaceD a i)).prod := by
  induction r with
  | zero =>
    have h1 : d k n 1 = 0 := by simpa using (d_c (n:=n) (1:k))
    simp [h1]
  | succ r ih =>
    let u := fun j : Fin r => a j.succ
    let q := fun j : Fin r => e j.succ
    have head : (List.ofFn (replaceD a 0)).prod = d k n (a 0) * (List.ofFn u).prod := by
      rw [List.ofFn_succ,List.prod_cons]
      simp [replaceD,u]
    have tail (i : Fin r) : (List.ofFn (replaceD a i.succ)).prod =
        a 0 * (List.ofFn (replaceD u i)).prod := by
      rw [List.ofFn_succ,List.prod_cons]
      simp [replaceD,u,Ne.symm (Fin.succ_ne_zero i)]; rfl
    have hu := ih u q (fun i => h i.succ)
    rw [Fin.sum_univ_succ,head,pre_first,show χ k 0 = 1 by simp [χ],one_smul,
      List.ofFn_succ,List.prod_cons,differential_step (h 0)]
    change d k n (a 0) * (List.ofFn u).prod + χ k (e 0) • (a 0 * d k n (List.ofFn u).prod) = _
    rw [hu,mul_sum,Finset.smul_sum]
    apply congrArg (d k n (a 0) * (List.ofFn u).prod + ·)
    refine sum_congr rfl fun i _ => ?_
    rw [tail,pre_succ,sign_sum,mul_smul_comm,mul_smul]

#print axioms differential_crossing
#print axioms hom_replace
#print axioms prod_diff
end HigherReconstruction.HRForms
