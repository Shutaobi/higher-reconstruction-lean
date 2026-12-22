import HigherReconstruction.D5GeoDiagonal

/-!
# The linear normalizer is scalar times signed permutation

The proof needs no choice of positive roots or inner-product
normalization. The five sign involutions pick out the coordinate
lines; Weyl transpositions force equality of the five squared scales.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]

theorem on_coordinates {F : GL K} {p : Equiv.Perm Index} {ε : Vec K}
    (h : ∀ i, F (basis i) = ε i • basis (p i)) (v : Vec K) (i : Index) :
    F v (p i) = ε i * v i := by
  conv_lhs => rw [decompose v]
  rw [map_sum,Finset.sum_apply]
  simp [h,basis,mul_comm]

def quadratic (v : Vec K) := ∑ i, v i ^ 2

theorem scaled_length (i : Index) (a : K) :
    quadratic (a • (basis i : Vec K)) = a^2 := by simp [quadratic,basis]

theorem preserves {G : GL K} (h : WeylMap G) (v : Vec K) :
    quadratic (G v) = quadratic v := by
  obtain ⟨p,ε,hε,_,e⟩ := h
  unfold quadratic
  rw [← Equiv.sum_comp p (fun i => G v i ^ 2)]
  simp only [on_coordinates e,mul_pow,hε,one_mul]

variable [CharZero K]

theorem fixed_by_flip {i : Index} (v : Vec K) (h : flip i v = v) :
    v = v i • (basis i : Vec K) := by
  funext j
  by_cases e : j = i
  · simp [e]
  · have h' := congrFun h j
    rw [flip_apply,sign,if_neg e,neg_one_mul] at h'
    have z : 2 * v j = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact h'
    have hv := (mul_eq_zero.mp z).resolve_left (by norm_num : (2:K) ≠ 0)
    simp [basis,e,hv]

theorem image_line {L : GL K} (hL : Normalizes L) (i : Index) :
    ∃ (j : Index) (a : K), a ≠ 0 ∧ L (basis i) = a • basis j := by
  let F := conj L (flip i)
  have di : Shadow F (Equiv.refl _) := diagonal_image hL i
  choose ε hε he using di
  have hfix : F (L (basis i)) = L (basis i) := by
    unfold F
    rw [conj_on,flip_basis,show (sign i i : K) = 1 from if_pos rfl,one_smul]
  have hn : L (basis i) ≠ 0 := by
    intro h
    exact basis_ne (K:=K) i (L.injective (by rw [h,map_zero]))
  have hj : ∃ j, L (basis i) j ≠ 0 := by
    by_contra! heq
    exact hn (funext heq)
  obtain ⟨j,hj⟩ := hj
  have e : ε j = 1 := by
    have hh := on_coordinates (p:=Equiv.refl _) he (L (basis i)) j
    rw [hfix,Equiv.refl_apply] at hh
    exact mul_right_cancel₀ hj (hh.symm.trans (one_mul _).symm)
  have hg : flip i (L.symm (basis j)) = L.symm (basis j) := by
    apply L.injective
    change F (basis j) = _
    rw [he,e,one_smul,Equiv.refl_apply,LinearEquiv.apply_symm_apply]
  have cg := fixed_by_flip _ hg
  let s := L.symm (basis j) i
  have hs : s ≠ 0 := by
    intro h
    apply basis_ne (K:=K) j
    rw [← L.apply_symm_apply (basis j),cg,show L.symm (basis j) i = 0 from h,
      zero_smul,map_zero]
  refine ⟨j,s⁻¹,inv_ne_zero hs,?_⟩
  have eq : basis j = s • L (basis i) := by
    calc
      _ = L (L.symm (basis j)) := (L.apply_symm_apply _).symm
      _ = _ := by rw [cg,map_smul]
  rw [eq,inv_smul_smul₀ hs]

omit [CharZero K] in
theorem inject_index {L : GL K} (p : Index → Index) (a : Vec K) (ha : ∀ i, a i ≠ 0)
    (he : ∀ i, L (basis i) = a i • basis (p i)) : Function.Injective p := by
  intro i j hij
  apply scaled_unique (i:=i) (j:=j) (u:=a j) (v:=a i) (ha j)
  apply L.injective
  rw [map_smul,map_smul,he,he,hij,smul_comm]

omit [CharZero K] in
theorem same_square {L : GL K} (hL : Normalizes L)
    (p : Index → Index) (a : Vec K)
    (he : ∀ i, L (basis i) = a i • basis (p i)) (i j : Index) : a i ^ 2 = a j ^ 2 := by
  have e := preserves (hL.1 _ (perm_weyl (Equiv.swap i j))) (L (basis i))
  rw [conj_on,perm_basis,Equiv.swap_apply_left,he,he,scaled_length,scaled_length] at e
  exact e.symm

def SignedScalar (L : GL K) : Prop :=
  ∃ (s : K) (p : Equiv.Perm Index) (ε : Vec K), s ≠ 0 ∧ (∀ i, ε i ^ 2 = 1) ∧
    ∀ v i, L v (p i) = s * ε i * v i

theorem normalizer {L : GL K} (hL : Normalizes L) : SignedScalar L := by
  choose p a ha he using image_line hL
  let q := Equiv.ofBijective p (Finite.injective_iff_bijective.mp (inject_index p a ha he))
  have eq : ∀ i, L (basis i) = a i • basis (q i) := he
  refine ⟨a 0,q,(fun i => a i / a 0),ha _,?_,?_⟩
  · intro i
    rw [div_pow,same_square hL p a he i 0,div_self (pow_ne_zero 2 (ha 0))]
  · intro v i
    rw [on_coordinates eq,mul_div_cancel₀ _ (ha 0)]

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
