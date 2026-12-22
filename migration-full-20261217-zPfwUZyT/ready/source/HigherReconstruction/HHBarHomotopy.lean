import HigherReconstruction.HHBarChains
import HigherReconstruction.HHBarAppend

/-!
# §4: the extra degeneracy contracts the augmented dg bar over k

The internal inherited sites, then the two sites touching the final letter,
and the two module actions are paired separately. No exactness, bar
comparison theorem, or choice of primitive is assumed.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)


theorem dg_ext {F G : Q →ₗ[k] T}
    (h : ∀ a, F (P.unsuspend (Finsupp.single a 1)) = G (P.unsuspend (Finsupp.single a 1))) :
    F = G := by
  have e : F.comp P.unsuspend.toLinearMap = G.comp P.unsuspend.toLinearMap := ext_letter h
  ext q
  obtain ⟨x,rfl⟩ := P.unsuspend.surjective q
  exact LinearMap.congr_fun e x

theorem dg_free_ext {F G : OnFree k A S T Q}
    (h : ∀ s w a, F ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)) =
                  G ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1))) :
    F = G := by
  apply free_ext
  intro s w q
  let f := TensorProduct.mk k (S ⊗[k] Words k A) Q (s ⊗ₜ[k] word w)
  have e : F.comp f = G.comp f := dg_ext P (h s w)
  exact LinearMap.congr_fun e q

theorem head_sign (M : Model k A R) (a : A) (r : List A) (x : T)
    (vanish : M.g a ≠ -1 → x = 0) :
    -(koszulSign k (degree M.g r) • x) = koszulSign k (degree M.g (a::r)) • x := by
  by_cases e : M.g a = -1
  · have he : degree M.g r = degree M.g (a::r) + 1 := by
      simp only [degree,List.map_cons,List.sum_cons,e]
      omega
    rw [he,← neg_sign,neg_smul,neg_neg]
  · simp [vanish e]

theorem b_one (M : Model k A R) (a : A) :
    M.b (word [a]) = letter (M.m [a]) := by
  have h : insertionSites [a] = [([],[a],[])] := rfl
  rw [Model.b,insertionBar_word,h]
  simp [insertAt,degree,koszulSign,word_nil]

-- Specialize the standard module identities to avoid the tensor product's
-- two definitional paths to its additive monoid during rewriting.
theorem free_neg_smul (a : k) (x : FreeTerm k A S Q) : (-a) • x = -(a • x) :=
  neg_smul a x

theorem free_smul_neg (a : k) (x : FreeTerm k A S Q) : a • (-x) = -(a • x) :=
  smul_neg a x

theorem free_sign_twice (a : ℤ) (x : FreeTerm k A S Q) :
    koszulSign k a • (koszulSign k a • x) = x :=
  sign_smul_involutive (k:=k) a x

theorem contraction_nil (s : S) (a : A) :
    let z := (s ⊗ₜ[k] word []) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)
    chainD P U (extraDegeneracy P z) + extraDegeneracy P (chainD P U z) =
      z - inclusion (augment P U z) := by
  dsimp only
  rw [h_letter,map_smul, List.nil_append,
    chainD_last P U s a [] [] a rfl (1:Q),chainD_nil,h_word,
    augment_word, inclusion_apply,b_one,P.dQ_one,
    P.dQ_apply,Model.d₁,unary_single,map_neg,P.unsuspend.symm_apply_apply,P.proj]
  simp [word_nil,koszulSign,degree,neg_smul,TensorProduct.tmul_neg,TensorProduct.neg_tmul]
  rw [free_neg_smul,one_smul]
  abel

set_option maxHeartbeats 800000 in
theorem contraction_step (s : S) (i : A) (r l : List A) (b a : A) (e : i::r=l++[b]) :
    let z := (s ⊗ₜ[k] word (i::r)) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)
    chainD P U (extraDegeneracy P z) + extraDegeneracy P (chainD P U z) = z := by
  dsimp only
  have hb := b_append_dg P l b a
  rw [← e] at hb
  have hs := head_sign M i r
     ((U.act (M.proj (Finsupp.single i 1)) s ⊗ₜ[k] word (k:=k) (r++[a])) ⊗ₜ[k] (1:Q))
     (by intro hi; simp [M.projGrade i hi])
  rw [h_letter,map_smul,List.cons_append,
     chainD_last P U s i (r++[a]) (i::r) a rfl (1:Q),
     chainD_last P U s i r l b e,map_add,map_sub,map_add,map_smul,map_smul,
     h_grade P s _ _ (b_grade M _),h_letter,h_word,h_word]
  rw [List.cons_append] at hb
  rw [hb, P.dQ_one, P.unsuspend.symm_apply_apply,letter_single,one_smul]
  simp only [mul_one, TensorProduct.tmul_zero, smul_zero, add_zero,
    TensorProduct.tmul_add,TensorProduct.add_tmul,TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_sub,TensorProduct.sub_tmul,
    neg_smul, smul_add,smul_sub, ← neg_sign,neg_neg]
  simp only [free_neg_smul,free_smul_neg,free_sign_twice]
  rw [hs]
  abel

theorem contraction_raw (z : FreeTerm k A S Q) :
    chainD P U (extraDegeneracy P z) + extraDegeneracy P (chainD P U z) =
      z - inclusion (augment P U z) := by
  have e : (chainD P U).comp (extraDegeneracy P) + (extraDegeneracy P).comp (chainD P U) =
      LinearMap.id - inclusion.comp (augment P U) := by
    apply dg_free_ext P
    intro s w a
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
    cases w with
    | nil => exact contraction_nil P U s a
    | cons i r =>
      obtain ⟨l,b,e⟩ : ∃ l b, i::r=l++[b] := by
        cases r using List.reverseRecOn with
        | nil => exact ⟨[],i,rfl⟩
        | append_singleton l b => exact ⟨i::l,b,rfl⟩
      rw [contraction_step P U s i r l b a e, augment_word]
      simp
  exact LinearMap.congr_fun e z

#print axioms contraction_raw
end HigherReconstruction.HHBarMap

