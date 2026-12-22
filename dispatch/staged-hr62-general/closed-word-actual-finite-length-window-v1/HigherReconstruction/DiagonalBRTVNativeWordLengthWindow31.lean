import HigherReconstruction.DiagonalBRTVNativeZeroPostChain31

/-! The ordinary finite-length filtration of the native direct sum of
words. Both the literal differential and degree-zero postcomposition
preserve it. The highest projection reads internalN exactly. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open scoped DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

def nativeWordWindow31 (A B : BoundedCoh R) (q : ℤ) : ℕ → Submodule k (Word k K A B q)
  | 0 => LinearMap.range (wordIn k K (A:=A) (B:=B) 0 q)
  | n+1 => nativeWordWindow31 A B q n ⊔ LinearMap.range (wordIn k K (A:=A) (B:=B) (n+1) q)

theorem nativeWordWindow_mono31 (A B : BoundedCoh R) (q : ℤ) :
    Monotone (nativeWordWindow31 k K A B q) :=
  monotone_nat_of_le_succ (fun _ => le_sup_left)

theorem nativeWordWindow_in31 (A B : BoundedCoh R) (q : ℤ) (n : ℕ)
    (z : (block k K A n B q : Type (u+1))) :
    wordIn k K n q z ∈ nativeWordWindow31 k K A B q n := by
  cases n with
  | zero => exact ⟨z,rfl⟩
  | succ n => exact Submodule.mem_sup_right ⟨z,rfl⟩

theorem nativeWordWindow_exists31 (A B : BoundedCoh R) (q : ℤ) (z : Word k K A B q) :
    ∃ n : ℕ, z ∈ nativeWordWindow31 k K A B q n := by
  classical
  refine DirectSum.induction_on z ?_ ?_ ?_
  · exact ⟨0,Submodule.zero_mem _⟩
  · intro n z
    exact ⟨n,nativeWordWindow_in31 k K A B q n z⟩
  · intro x y hx hy
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨max m n, Submodule.add_mem _
      (nativeWordWindow_mono31 k K A B q (le_max_left _ _) hm)
      (nativeWordWindow_mono31 k K A B q (le_max_right _ _) hn)⟩

theorem nativeWordWindow_d31 (A B : BoundedCoh R) (q : ℤ) (n : ℕ)
    (z : Word k K A B q) (hz : z ∈ nativeWordWindow31 k K A B q n) :
    wordD31 k K q z ∈ nativeWordWindow31 k K A B (q+1) n := by
  induction n generalizing z with
  | zero =>
      obtain ⟨x,rfl⟩ := hz
      rw [wordD31_wordIn_zero]
      exact nativeWordWindow_in31 k K A B (q+1) 0 _
  | succ n ih =>
      obtain ⟨l,hl,y,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add,wordD31_wordIn_succ]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (ih l hl))
        (Submodule.add_mem _ (nativeWordWindow_in31 k K A B (q+1) (n+1) _)
          (Submodule.mem_sup_left (nativeWordWindow_in31 k K A B (q+1) n _)))

theorem nativeWordWindow_post31 (s : Homogeneous B C 0) (q : ℤ) (n : ℕ)
    (z : Word k K A B q) (hz : z ∈ nativeWordWindow31 k K A B q n) :
    nativeZeroPostWord31 k K s q z ∈ nativeWordWindow31 k K A C q n := by
  induction n generalizing z with
  | zero =>
      obtain ⟨x,rfl⟩ := hz
      rw [nativeZeroPostWord_in31]
      exact nativeWordWindow_in31 k K A C q 0 _
  | succ n ih =>
      obtain ⟨l,hl,y,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add,nativeZeroPostWord_in31]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (ih l hl))
        (nativeWordWindow_in31 k K A C q (n+1) _)

private def nativeWordTopCell31 (A B : BoundedCoh R) (q : ℤ) (n j : ℕ) :
    (block k K A j B q : Type (u+1)) →ₗ[k] (block k K A n B q : Type (u+1)) := by
  classical
  by_cases h : j=n
  · subst j
    exact LinearMap.id
  · exact 0

def nativeWordTop31 (A B : BoundedCoh R) (q : ℤ) (n : ℕ) :
    Word k K A B q →ₗ[k] (block k K A n B q : Type (u+1)) := by
  classical
  exact DirectSum.toModule k ℕ (block k K A n B q : Type (u+1))
    (nativeWordTopCell31 k K A B q n)

theorem nativeWordTop_same31 (A B : BoundedCoh R) (q : ℤ) (n : ℕ)
    (z : (block k K A n B q : Type (u+1))) :
    nativeWordTop31 k K A B q n (wordIn k K n q z) = z := by
  rw [nativeWordTop31,wordIn,DirectSum.toModule_lof]
  simp [nativeWordTopCell31]

theorem nativeWordTop_ne31 (A B : BoundedCoh R) (q : ℤ) (n j : ℕ) (h : j≠n)
    (z : (block k K A j B q : Type (u+1))) :
    nativeWordTop31 k K A B q n (wordIn k K j q z) = 0 := by
  rw [nativeWordTop31,wordIn,DirectSum.toModule_lof]
  simp [nativeWordTopCell31,h]

theorem nativeWordTop_vanish31 (A B : BoundedCoh R) (q : ℤ) (n j : ℕ) (hn : n<j)
    (z : Word k K A B q) (hz : z ∈ nativeWordWindow31 k K A B q n) :
    nativeWordTop31 k K A B q j z = 0 := by
  induction n generalizing z with
  | zero =>
      obtain ⟨x,rfl⟩ := hz
      exact nativeWordTop_ne31 k K A B q j 0 (Nat.ne_of_lt hn) x
  | succ n ih =>
      obtain ⟨l,hl,y,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add,ih (Nat.lt_trans (Nat.lt_succ_self n) hn) l hl,
        nativeWordTop_ne31 k K A B q j (n+1) (Nat.ne_of_lt hn),zero_add]

theorem nativeWordWindow_head31 (A B : BoundedCoh R) (q : ℤ) (n : ℕ)
    (x : Word k K A B q) (hx : x ∈ nativeWordWindow31 k K A B q (n+1))
    (hd : wordD31 k K q x ∈ nativeWordWindow31 k K A B (q+1) n) :
    ∃ (l : Word k K A B q) (z : (block k K A (n+1) B q : Type (u+1))),
      l ∈ nativeWordWindow31 k K A B q n ∧ x = l + wordIn k K (n+1) q z ∧
      internalN k K A (n+1) B q z = 0 := by
  obtain ⟨l,hl,y,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨l,z,hl,rfl,?_⟩
  have ht := nativeWordTop_vanish31 k K A B (q+1) n (n+1) (Nat.lt_succ_self n) _ hd
  rw [map_add,wordD31_wordIn_succ,map_add,map_add] at ht
  rw [nativeWordTop_vanish31 k K A B (q+1) n (n+1) (Nat.lt_succ_self n) _
      (nativeWordWindow_d31 k K A B q n l hl),
    nativeWordTop_same31,nativeWordTop_ne31 k K A B (q+1) (n+1) n (Nat.ne_of_lt (Nat.lt_succ_self n)),
    zero_add,add_zero] at ht
  exact ht

#print axioms nativeWordWindow_exists31
#print axioms nativeWordWindow_d31
#print axioms nativeWordWindow_post31
#print axioms nativeWordWindow_head31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
