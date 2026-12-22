import HigherReconstruction.HHBarUnitHomotopy

/-!
# §4: a finite normalization algorithm on algebraic Hochschild cochains

The full cochain group is a subspace of *all* linear maps out of the
direct sum of words, not finite-support functions on words. Only word
length, not the number of words, is bounded at a given degree.
A cochain whose differential is normalized is modified by a coboundary,
one unit position at a time. This covers both cycles and primitives.
-/

namespace HigherReconstruction.HHBarMap.Normalization
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] (M : Model k A R) (D : Actions k R V)


def raw (V : Type*) [AddCommGroup V] [Module k V] (p : ℤ) : Submodule k (C k A V) where
  carrier := {φ | ∀ w, degree M.g w ≠ -p → φ (word w) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro φ ψ hφ hψ w hw
    rw [LinearMap.add_apply,hφ w hw,hψ w hw,zero_add]
  smul_mem' := by
    intro c φ hφ w hw
    rw [LinearMap.smul_apply,hφ w hw,smul_zero]

theorem mem_raw {p : ℤ} {φ : C k A V} :
    φ ∈ raw M V p ↔ ∀ w, degree M.g w ≠ -p → φ (word w) = 0 := Iff.rfl

theorem normal_le_raw (V : Type*) [AddCommGroup V] [Module k V] (p : ℤ) :
    cochains k V M.g M.u p ≤ raw M V p := by
  intro φ h
  exact (mem_raw M).mpr fun w hw => mem_cochains.mp h w (.inr hw)

theorem raw_delta_grade {p : ℤ} {φ : Words k A →ₗ[k] V}
    (hφ : φ ∈ raw M V p) (w : List A) (off : degree M.g w ≠ -(p+1)) :
    delta M D φ (word w) = 0 := by
  have ha : φ (M.b (word w)) = 0 :=
    linear_kill φ (P := fun z => degree M.g z = degree M.g w + 1)
      (fun z hz => (mem_raw M).mp hφ z (by omega)) (b_grade M w)
  have hl : conv D.left M.τ φ (word w) = 0 := by
    cases w with
    | nil => exact conv_τ_left_nil M _ _
    | cons a w =>
      rw [conv_τ_left]
      by_cases g : M.g a = -1
      · change M.g a + degree M.g w ≠ _ at off
        rw [(mem_raw M).mp hφ w (by omega), map_zero]
      · rw [M.projGrade a g, map_zero]; rfl
  have hr : conv D.right.flip (φ.comp (parity M.g)) M.τ (word w) = 0 := by
    cases w using List.reverseRecOn with
    | nil => exact conv_τ_right_nil M _ _
    | append_singleton w a =>
      rw [right_term]
      by_cases g : M.g a = -1
      · rw [degree_append, show degree M.g [a] = -1 by simp [degree,g]] at off
        rw [(mem_raw M).mp hφ w (by omega), map_zero, smul_zero]
      · rw [M.projGrade a g, map_zero, LinearMap.zero_apply, smul_zero]
  rw [delta_eq, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, ha, hl, hr]
  simp


theorem raw_delta {p : ℤ} {φ : C k A V} (h : φ ∈ raw M V p) :
    delta M D φ ∈ raw M V (p+1) :=
  (mem_raw M).mpr (raw_delta_grade M D h)

theorem raw_H {p : ℤ} {φ : C k A V} (h : φ ∈ raw M V p) (i : ℕ) :
    unitH M φ i ∈ raw M V (p-1) := by
  apply (mem_raw M).mpr
  intro w hw
  have e : degree M.g (w.take i) + degree M.g (w.drop i) = degree M.g w := by
    rw [← degree_append,List.take_append_drop]
  have off : degree M.g (w.take i ++ M.u :: w.drop i) ≠ -p := by
    rw [degree_append,show degree M.g (M.u :: w.drop i) =
      M.g M.u + degree M.g (w.drop i) by rfl,M.unitGrade]
    omega
  rw [unitH_word,(mem_raw M).mp h _ off,smul_zero]

theorem raw_bound {p : ℤ} {φ : C k A V} (h : φ ∈ raw M V p)
    (w : List A) (long : p < w.length) : φ (word w) = 0 := by
  have e := degree_le_length M.g M.nonpos w
  exact (mem_raw M).mp h w (by omega)

theorem normal_iff {p : ℤ} {φ : C k A V} :
    φ ∈ cochains k V M.g M.u p ↔ φ ∈ raw M V p ∧ Earlier M φ p.toNat := by
  constructor
  · intro h
    exact ⟨normal_le_raw M V p h,fun l r _ => mem_cochains.mp h _ (.inl (by simp))⟩
  · rintro ⟨h,he⟩
    apply mem_cochains.mpr
    rintro w (hw|hw)
    · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hw
      by_cases small : l.length < p.toNat
      · exact he l r small
      exact raw_bound M h _ (by simp only [List.length_append,List.length_cons]; omega)
    · exact (mem_raw M).mp h w hw

theorem normalize_steps {p : ℤ} {φ : C k A V} (h : φ ∈ raw M V p)
    (dh : delta M D φ ∈ cochains k V M.g M.u (p+1)) (i : ℕ) :
    ∃ β ∈ raw M V (p-1), Earlier M (φ - delta M D β) i := by
  induction i with
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ h => by omega⟩
  | succ i ih =>
    obtain ⟨β,hβ,e⟩ := ih
    have hb := raw_delta M D hβ
    rw [Int.sub_add_cancel] at hb
    let ψ := φ - delta M D β
    have hs : ψ ∈ raw M V p := Submodule.sub_mem _ h hb
    have ds : delta M D ψ = delta M D φ := by unfold ψ; rw [map_sub,delta_sq,sub_zero]
    have hd : Earlier M (delta M D ψ) (i+1) := by
      rw [ds]
      exact fun l r _ => mem_cochains.mp dh _ (.inl (by simp))
    refine ⟨β + unitH M ψ i,Submodule.add_mem _ hβ (raw_H M hs i),?_⟩
    rw [map_add,← sub_sub]
    exact unitH_step M D ψ i e hd

theorem normalize {p : ℤ} {φ : C k A V} (h : φ ∈ raw M V p)
    (dh : delta M D φ ∈ cochains k V M.g M.u (p+1)) :
    ∃ β ∈ raw M V (p-1), φ - delta M D β ∈ cochains k V M.g M.u p ∧
      delta M D (φ - delta M D β) = delta M D φ := by
  obtain ⟨β,hβ,e⟩ := normalize_steps M D h dh p.toNat
  have hb := raw_delta M D hβ
  rw [Int.sub_add_cancel] at hb
  exact ⟨β,hβ,(normal_iff M).mpr ⟨Submodule.sub_mem _ h hb,e⟩,by rw [map_sub,delta_sq,sub_zero]⟩

#print axioms raw_bound
#print axioms normalize
end HigherReconstruction.HHBarMap.Normalization

