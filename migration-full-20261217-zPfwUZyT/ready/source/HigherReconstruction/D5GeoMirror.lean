import HigherReconstruction.D5GeoOrbit

/-!
# D₅ principal locus = complement of the root hyperplanes

The product-one condition matters at a vector with exactly one zero
coordinate: a lone sign change is not a Weyl element.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]


def Mirror (v : Vec K) : Prop :=
  ∃ i j, i ≠ j ∧ (v i = v j ∨ v i = -v j)

def Principal (v : Vec K) : Prop :=
  ∀ w : GL K, WeylMap w → w v = v → ∀ u, w u = u

def signMatrix (ε : Vec K) (he : ∀ i, ε i^2 = 1) : GL K where
  toFun v j := ε j * v j
  invFun v j := ε j * v j
  left_inv v := by funext j; change ε j * (ε j * v j) = v j; rw [← mul_assoc,← pow_two,he,one_mul]
  right_inv v := by funext j; change ε j * (ε j * v j) = v j; rw [← mul_assoc,← pow_two,he,one_mul]
  map_add' _ _ := by funext i; exact mul_add _ _ _
  map_smul' _ _ := by funext i; exact mul_left_comm _ _ _

theorem signed_basis (p : Equiv.Perm Index) (ε : Vec K) (he : ∀ i, ε i^2 = 1)
    (i : Index) : ((signMatrix ε he).trans (perm p)) (basis i) = ε i • basis (p i) := by
  have e : signMatrix ε he (basis i) = ε i • (basis i : Vec K) := by
    funext j
    by_cases h : j = i
    · rw [h];rfl
    · change ε j * basis i j = ε i * basis i j
      simp [basis,h]
  rw [LinearEquiv.trans_apply,e,map_smul,perm_basis]

theorem pair_switch (i j : Index) (hne : i ≠ j) (a : K) (ha : a^2 = 1) :
    ∃ w : GL K, WeylMap w ∧ w (basis i) = a • basis j ∧
      ∀ v : Vec K, v i = a * v j → w v = v := by
  let ε : Vec K := fun k => if k=i ∨ k=j then a else 1
  have hε (k) : ε k^2 = 1 := by unfold ε; split <;> simp [ha]
  have hi : ε i = a := if_pos (Or.inl rfl)
  have hj : ε j = a := if_pos (Or.inr rfl)
  have he (k) (h : k ≠ i) (g : k ≠ j) : ε k = 1 := if_neg (not_or.mpr ⟨h,g⟩)
  have prod : (∏ k, ε k) = 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩),hj]
    have r : ∏ k ∈ (Finset.univ.erase i).erase j, ε k = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      exact he _ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
    rw [r,mul_one,← pow_two,ha]
  let p := Equiv.swap i j
  let w := (signMatrix ε hε).trans (perm p)
  have hw : ∀ k, w (basis k) = ε k • basis (p k) := signed_basis p ε hε
  refine ⟨w,⟨p,ε,hε,prod,hw⟩,?_,?_⟩
  · rw [hw,hi,show p i = j from Equiv.swap_apply_left i j]
  · intro v hv
    funext l
    obtain ⟨k,rfl⟩ := p.surjective l
    rw [on_coordinates hw]
    by_cases h : k=i
    · rw [h,hi,show p i = j from Equiv.swap_apply_left i j,hv,← mul_assoc,← pow_two,ha,one_mul]
    by_cases g : k=j
    · rw [g,hj,show p j = i from Equiv.swap_apply_right i j,hv]
    rw [he _ h g,show p k = k from Equiv.swap_apply_of_ne_of_ne h g,one_mul]

theorem principal_not_mirror (v : Vec K) (hp : Principal v) : ¬ Mirror v := by
  rintro ⟨i,j,hne,h⟩
  have e : ∃ a : K, a^2 = 1 ∧ v i = a * v j := by
    rcases h with h|h
    · exact ⟨1,by simp,by rw [one_mul,h]⟩
    · exact ⟨-1,by simp,by rw [neg_one_mul,h]⟩
  obtain ⟨a,ha,hv⟩ := e
  obtain ⟨w,hw,hw',hfix⟩ := pair_switch i j hne a ha
  exact hne (scaled_unique (one_ne_zero (α:=K))
    (((one_smul K (basis i : Vec K)).trans (hp w hw (hfix v hv) _).symm).trans hw'))

theorem principal_iff (v : Vec K) : Principal v ↔ ¬ Mirror v := by
  refine ⟨principal_not_mirror v,?_⟩
  rintro h w ⟨p,ε,hε,hprod,hw⟩ hv u
  have e (i) : v (p i) = ε i * v i := by rw [← on_coordinates hw,hv]
  have hp (i) : p i = i := by
    by_contra hn
    apply h
    refine ⟨p i,i,hn,?_⟩
    rcases sq_eq_one_iff.mp (hε i) with a|a
    · left;rw [e,a,one_mul]
    · right;rw [e,a,neg_one_mul]
  have nz (i) (hn : v i ≠ 0) : ε i = 1 := by
    apply mul_right_cancel₀ hn
    rw [← e,hp,one_mul]
  have every (i) : ε i = 1 := by
    by_cases hn : v i = 0
    · have hrest : ∏ j ∈ Finset.univ.erase i, ε j = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        apply nz
        intro hz
        exact h ⟨j,i,(Finset.mem_erase.mp hj).1,Or.inl (hz.trans hn.symm)⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hrest,mul_one] at hprod
      exact hprod
    exact nz i hn
  funext j
  simpa only [hp,every,one_mul] using on_coordinates hw u j


end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
