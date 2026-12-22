import HigherReconstruction.HHBarWeights

/-!
# §4: the full bar differential is a dg right-Q differential

Rather than invoking a bar-resolution theorem, prove D² = 0 by induction.
Its defect D² commutes with h by the contraction identity and the
augmentation equations. It is also Q-linear by cancellation of the two
Leibniz terms. Thus the empty-word case propagates to all tensors.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



theorem DGSide.dQ_product_right (a : A) (q : Q) :
    P.dQ (P.unsuspend (Finsupp.single a 1) * q) =
      P.dQ (P.unsuspend (Finsupp.single a 1)) * q +
      koszulSign k (M.g a + 1) • (P.unsuspend (Finsupp.single a 1) * P.dQ q) := by
  let x := P.unsuspend (Finsupp.single a 1)
  have e : P.dQ.comp (LinearMap.mul k Q x) =
      (LinearMap.mul k Q (P.dQ x)) + koszulSign k (M.g a+1) •
        (LinearMap.mul k Q x).comp P.dQ := dg_ext P (P.dQ_product a)
  exact LinearMap.congr_fun e q

theorem mulQ_zero (z : FreeTerm k A S Q) : mulQ (0:Q) z = 0 := by
  have e : mulQ (A:=A) (k:=k) (S:=S) (0:Q) = 0 := by
    apply free_ext
    intro s w q
    simp
  rw [e,LinearMap.zero_apply]

theorem chainD_mul_atom (s : S) (w : List A) (a : A) (q : Q) :
    let z := (s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)
    chainD P U (mulQ q z) = mulQ q (chainD P U z) +
      koszulSign k (degree M.g w+(M.g a+1)) • mulQ (P.dQ q) z := by
  dsimp only
  rw [mulQ_tmul]
  cases w with
  | nil =>
    rw [chainD_nil,chainD_nil,P.dQ_product_right,
      TensorProduct.tmul_add,TensorProduct.tmul_smul,mulQ_tmul,mulQ_tmul]
    simp [degree]
  | cons i r =>
    obtain ⟨l,b,e⟩ : ∃ l b, i::r=l++[b] := by
      cases r using List.reverseRecOn with
      | nil => exact ⟨[],i,rfl⟩
      | append_singleton l b => exact ⟨i::l,b,rfl⟩
    rw [chainD_last P U s i r l b e,chainD_last P U s i r l b e,
      P.dQ_product_right,TensorProduct.tmul_add,TensorProduct.tmul_smul,
      map_add,map_sub,map_add,map_smul,map_smul]
    simp only [mulQ_tmul,mul_assoc,smul_add,smul_smul,← koszulSign_add,add_assoc]

theorem chainD_mul {n : ℤ} {z : FreeTerm k A S Q} (hz : z ∈ chainWeight P S n) (q : Q) :
    chainD P U (mulQ q z) = mulQ q (chainD P U z) + koszulSign k n • mulQ (P.dQ q) z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,w,a,hn,rfl⟩ := hx
    subst n
    exact chainD_mul_atom P U s w a q
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,hx,hy,smul_add]
    abel
  | smul c x _ hx =>
    simp only [map_smul,hx,smul_add,smul_smul]
    rw [mul_comm c]

theorem chainDD_mul {n : ℤ} {z : FreeTerm k A S Q} (hz : z ∈ chainWeight P S n) (q : Q) :
    chainD P U (chainD P U (mulQ q z)) = mulQ q (chainD P U (chainD P U z)) := by
  rw [chainD_mul P U hz,map_add,map_smul,chainD_mul P U (chainD_grade P U hz),
      chainD_mul P U hz,P.dQ_sq,mulQ_zero,smul_zero,add_zero,← neg_sign,free_neg_smul]
  abel

theorem chainDD_h (z : FreeTerm k A S Q) :
    chainD P U (chainD P U (extraDegeneracy P z)) =
    extraDegeneracy P (chainD P U (chainD P U z)) := by
  have e := congrArg (chainD P U) (contraction_raw P U z)
  rw [map_add,map_sub,chainD_inclusion,sub_zero] at e
  have f := contraction_raw P U (chainD P U z)
  rw [augment_chainD,map_zero,sub_zero] at f
  exact add_right_cancel (e.trans (f.symm.trans (add_comm _ _)))

theorem chainDD_word (s : S) (w : List A) (q : Q) :
    chainD P U (chainD P U ((s ⊗ₜ[k] word w) ⊗ₜ[k] q)) = 0 := by
  induction w using List.reverseRecOn generalizing q with
  | nil => rw [chainD_nil,chainD_nil,P.dQ_sq,TensorProduct.tmul_zero]
  | append_singleton w a ih =>
    have e := chainDD_h P U ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1))
    rw [h_letter,map_smul,map_smul,ih,map_zero,free_neg_smul,neg_eq_zero] at e
    have e' := congrArg (fun z : FreeTerm k A S Q => koszulSign k (degree M.g w) • z) e
    dsimp only at e'
    rw [free_sign_twice,smul_zero] at e'
    have h := chainDD_mul P U (weight_one P s (w++[a])) q
    rwa [mulQ_tmul,one_mul,e',map_zero] at h

theorem chainD_sq : (chainD P U).comp (chainD P U) = 0 := by
  apply free_ext
  exact chainDD_word P U

#print axioms chainD_mul
#print axioms chainD_sq
end HigherReconstruction.HHBarMap

