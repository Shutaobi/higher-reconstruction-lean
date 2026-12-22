import HigherReconstruction.PeifferNodeAtlas

/-! # Generators of the cone ring, the chart rings, and the twisting module -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

def axis := mon k (1,0,0)
def generators : Set (Laurent k) := {axis k,U k,V k,W k}

theorem axis_pow (l : ℕ) : axis k ^ l = mon k (l,0,0) := by
  induction l with
  | zero => exact (pow_zero _).trans (mon_zero k).symm
  | succ n ih => rw [pow_succ,ih,axis,mon_add];rfl

theorem U_pow (n : ℕ) : U k ^ n = mon k (0,n,0) := by
  induction n with
  | zero => exact (pow_zero _).trans (mon_zero k).symm
  | succ n ih => rw [pow_succ,ih,U,mon_add];rfl

theorem W_pow (n : ℕ) : W k ^ n = mon k (0,n,(n:ℤ)) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero];exact (mon_zero k).symm
  | succ n ih => rw [pow_succ,ih,W,mon_add,Nat.cast_succ];rfl

theorem V_pow (n : ℕ) : V k ^ n = mon k (0,n,2*(n:ℤ)) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,mul_zero];exact (mon_zero k).symm
  | succ n ih => rw [pow_succ,ih,V,mon_add,Nat.cast_succ,mul_add,mul_one];rfl

theorem decompose {l m : ℕ} {i : ℤ} (h : 0 ≤ i) (g : i ≤ 2*(m:ℤ)) :
    ∃ p q r : ℕ, mon k (l,m,i) = axis k ^ l * (U k ^ p*W k ^ q*V k ^ r) := by
  obtain ⟨p,q,r,a,b⟩ : ∃ p q r : ℕ, p+q+r=m ∧ (q:ℤ)+2*(r:ℤ)=i := by
    by_cases e : i ≤ m
    · exact ⟨m-i.toNat,i.toNat,0,by omega,by omega⟩
    · exact ⟨0,(2*(m:ℤ)-i).toNat,(i-m).toNat,by omega,by omega⟩
  refine ⟨p,q,r,?_⟩
  rw [axis_pow,U_pow,W_pow,V_pow,mon_add,mon_add,mon_add]
  simp only [Prod.mk_add_mk,zero_add,add_zero,a,b]

theorem common_le (B : Subalgebra k (Laurent k)) (h : generators k ⊆ B) :
    cone k ≤ B := by
  have hs : axis k ∈ B := h (by simp [generators])
  have hu : U k ∈ B := h (by simp [generators])
  have hv : V k ∈ B := h (by simp [generators])
  have hw : W k ∈ B := h (by simp [generators])
  intro x hx
  have z : (x : Weight →₀ k) ∈ Common k 0 := (cone_section k x).mp hx
  rw [←AddMonoidAlgebra.sum_single x]
  apply B.sum_mem
  rintro ⟨l,m,i⟩ hi
  have g : 0 ≤ i ∧ i ≤ 2*(m:ℤ)+0 := (Finsupp.mem_supported k _).mp z hi
  obtain ⟨p,q,r,e⟩ := decompose k (l:=l) (m:=m) g.1 (by omega)
  have f : x (l,m,i) • mon k (l,m,i) = AddMonoidAlgebra.single (l,m,i) (x (l,m,i)) := by
    change _ • (Finsupp.single _ 1 : Weight →₀ k) = Finsupp.single _ _
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [←f,e]
  exact B.smul_mem (B.mul_mem (B.pow_mem hs _) (B.mul_mem
    (B.mul_mem (B.pow_mem hu _) (B.pow_mem hw _)) (B.pow_mem hv _))) _

theorem generated : cone k = Algebra.adjoin k (generators k) := by
  refine le_antisymm (common_le k _ Algebra.subset_adjoin) (Algebra.adjoin_le ?_)
  simp only [generators,Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
  exact ⟨cone_mon k (1,0,0) (by simp [left,right]),
    cone_mon k (0,1,0) (by simp [left,right]),cone_mon k (0,1,2) (by simp [left,right]),
    cone_mon k (0,1,1) (by simp [left,right])⟩

theorem chartU_generated : chartU k = Algebra.adjoin k ({axis k,U k,T k}:Set (Laurent k)) := by
  let B := Algebra.adjoin k ({axis k,U k,T k}:Set (Laurent k))
  have hu : U k ∈ B := Algebra.subset_adjoin (by simp)
  have ht : T k ∈ B := Algebra.subset_adjoin (by simp)
  have hw : W k ∈ B := (UT k) ▸ B.mul_mem hu ht
  have hv : V k ∈ B := (WT k) ▸ B.mul_mem hw ht
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rw [first_chart,attach]
    exact sup_le (common_le k B (by
      simp only [generators,Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      exact ⟨Algebra.subset_adjoin (by simp),hu,hv,hw⟩))
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht))
  · simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨Finsupp.single_mem_supported k 1 (show (1,0,0) ∈ left from by simp [left]),
      Finsupp.single_mem_supported k 1 (show (0,1,0) ∈ left from by simp [left]),
      Finsupp.single_mem_supported k 1 (show (0,0,1) ∈ left from by simp [left])⟩

theorem chartW_generated : chartW k = Algebra.adjoin k ({axis k,V k,J k}:Set (Laurent k)) := by
  let B := Algebra.adjoin k ({axis k,V k,J k}:Set (Laurent k))
  have hv : V k ∈ B := Algebra.subset_adjoin (by simp)
  have hj : J k ∈ B := Algebra.subset_adjoin (by simp)
  have hw : W k ∈ B := (VJ k) ▸ B.mul_mem hv hj
  have hu : U k ∈ B := (WJ k) ▸ B.mul_mem hw hj
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rw [second_chart,attach]
    exact sup_le (common_le k B (by
      simp only [generators,Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      exact ⟨Algebra.subset_adjoin (by simp),hu,hv,hw⟩))
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hj))
  · simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨Finsupp.single_mem_supported k 1 (show (1,0,0) ∈ right 0 from by simp [right]),
      Finsupp.single_mem_supported k 1 (show (0,1,2) ∈ right 0 from by simp [right]),
      Finsupp.single_mem_supported k 1 (show (0,0,-1) ∈ right 0 from by simp [right])⟩

#print axioms generated
#print axioms chartU_generated
#print axioms chartW_generated
end HigherReconstruction.ResidueDual.Node.Cech
