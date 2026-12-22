import HigherReconstruction.PeifferNodeRees

/-! # The two ratio charts and their gluing
U=a², W=ab, V=b², T=b/a, J=a/b. In the common Laurent domain
U and W are regular, U*T=W and W*J=U. Thus the two usual blowup
chart subalgebras R[W/U] and R[U/W] have exactly the monomial
regions previously used by the Čech complex.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

def U := mon k (0,1,0)
def W := mon k (0,1,1)
def V := mon k (0,1,2)
def T := mon k (0,0,1)
def J := mon k (0,0,-1)

theorem UT : U k*T k=W k := mon_add k _ _
theorem WJ : W k*J k=U k := mon_add k _ _
theorem WT : W k*T k=V k := mon_add k _ _
theorem VJ : V k*J k=W k := mon_add k _ _
theorem TJ : T k*J k=1 := (mon_add k _ _).trans (mon_zero k)
theorem relation_uv : U k*V k=W k*W k := (mon_add k _ _).trans (mon_add k (0,1,1) (0,1,1)).symm

theorem unique_T (x : Laurent k) : U k*x=W k ↔ x=T k :=
  ⟨fun h => regular k _ (h.trans (UT k).symm),by rintro rfl;exact UT k⟩

theorem unique_J (x : Laurent k) : W k*x=U k ↔ x=J k :=
  ⟨fun h => regular k _ (h.trans (WJ k).symm),by rintro rfl;exact WJ k⟩

theorem transition : V k=(T k)^2*U k := by
  rw [pow_two,mul_comm _ (U k),←mul_assoc,UT,WT]

theorem positive_power (n : ℕ) : T k ^ n = mon k (0,0,(n:ℤ)) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero];exact (mon_zero k).symm
  | succ n ih =>
    rw [pow_succ,ih,T,mon_add,Nat.cast_succ]
    rfl

theorem negative_power (n : ℕ) : J k ^ n = mon k (0,0,-(n:ℤ)) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,neg_zero];exact (mon_zero k).symm
  | succ n ih =>
    rw [pow_succ,ih,J,mon_add,Nat.cast_succ,neg_add]
    rfl

def attach (q : Laurent k) := cone k ⊔ Algebra.adjoin k ({q}:Set (Laurent k))

theorem prod_mem (q : Laurent k) (p : Weight) (hp : p ∈ left ∩ right 0) (n : ℕ) :
    mon k p*q^n ∈ attach k q :=
  (attach k q).mul_mem ((le_sup_left : cone k ≤ attach k q) (cone_mon k p hp))
    ((attach k q).pow_mem ((le_sup_right : Algebra.adjoin k {q} ≤ attach k q)
      (Algebra.subset_adjoin (Set.mem_singleton q))) _)

theorem first_chart : chartU k=attach k (T k) := by
  apply le_antisymm
  · apply region_le
    rintro ⟨l,m,i⟩ hi
    change 0 ≤ i at hi
    have g := prod_mem k (T k) (l,m,0) (by simp [left,right];omega) i.toNat
    rw [positive_power,mon_add,Int.toNat_of_nonneg hi] at g
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using g
  · apply sup_le inf_le_left
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact Finsupp.single_mem_supported k 1 (show (0,0,1) ∈ left from by simp [left])

theorem second_chart : chartW k=attach k (J k) := by
  apply le_antisymm
  · apply region_le
    rintro ⟨l,m,i⟩ hi
    change i ≤ 2*(m:ℤ)+0 at hi
    have g := prod_mem k (J k) (l,m,2*(m:ℤ)) (by simp [left,right];omega) (2*(m:ℤ)-i).toNat
    rw [negative_power,mon_add,Int.toNat_of_nonneg (by omega),
      show (l,m,2*(m:ℤ))+(0,0,-(2*(m:ℤ)-i))=(l,m,i) by
        change (l+0,m+0,2*(m:ℤ)+-(2*(m:ℤ)-i)) = _
        rw [add_zero,add_zero];congr 1;congr 1;omega] at g
    exact g
  · apply sup_le inf_le_right
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact Finsupp.single_mem_supported k 1 (show (0,0,-1) ∈ right 0 from by simp [right])

theorem union_generates : chartU k ⊔ chartW k = ⊤ := by
  apply top_unique
  intro x _
  let B := chartU k ⊔ chartW k
  rw [←AddMonoidAlgebra.sum_single x]
  apply B.sum_mem
  intro p _
  have h : p ∈ left ∪ right 0 := by rw [(cover_iff 0).mpr (by decide)];exact Set.mem_univ _
  rcases h with a|b
  · exact ((le_sup_left : chartU k ≤ B) (Finsupp.single_mem_supported k _ a))
  · exact ((le_sup_right : chartW k ≤ B) (Finsupp.single_mem_supported k _ b))

theorem overlap_u : chartU k ⊔ Algebra.adjoin k {J k} = ⊤ := by
  apply top_unique
  rw [←union_generates,second_chart]
  exact sup_le le_sup_left (sup_le (inf_le_left.trans le_sup_left) le_sup_right)

theorem overlap_w : chartW k ⊔ Algebra.adjoin k {T k} = ⊤ := by
  apply top_unique
  rw [←union_generates,first_chart]
  exact sup_le (sup_le (inf_le_right.trans le_sup_left) le_sup_right) le_sup_left

#print axioms first_chart
#print axioms second_chart
#print axioms overlap_u
#print axioms overlap_w
end HigherReconstruction.ResidueDual.Node.Cech
