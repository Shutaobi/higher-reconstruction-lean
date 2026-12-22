import HigherReconstruction.HHBarElevFiber
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Representatives and primitives for the two-periodic unary comparison
need not be chosen homogeneous. The relevant summand is selected here. -/

def sieve (k : Type*) [Field k] (d : Bool) (g : A → ℤ) (n : ℤ) :
    Letters k A →ₗ[k] Letters k A where
  toFun := Finsupp.filter (fun a => g a ≡ n [ZMOD step d])
  map_add' x y := by
    ext a
    simp only [Finsupp.filter_apply,Finsupp.add_apply]
    split <;> simp
  map_smul' r x := by
    ext a
    simp only [Finsupp.filter_apply,Finsupp.smul_apply,RingHom.id_apply]
    split <;> simp

theorem sieve_apply (x : Letters k A) (a : A) :
    sieve k d g n x a = if g a ≡ n [ZMOD step d] then x a else 0 :=
  Finsupp.filter_apply _ _ _

theorem sieve_mem (d : Bool) (g : A → ℤ) (n : ℤ) (x : Letters k A) :
    sieve k d g n x ∈ Bucket k d g n := by
  apply bucket_iff.mpr
  intro a ha
  by_contra e
  apply Finsupp.mem_support_iff.mp ha
  exact (sieve_apply x a).trans (if_neg e)

theorem sieve_id {x : Letters k A} (h : x ∈ Bucket k d g n) :
    sieve k d g n x = x := by
  ext a
  rw [sieve_apply]
  split
  · rfl
  · rename_i ne
    by_contra e
    exact ne (bucket_iff.mp h a (Finsupp.mem_support_iff.mpr (Ne.symm e)))

variable {δ : ℤ} {f : List A → Letters k B}

theorem Parity.residue (hf : Parity g h δ f) (d : Bool) (a : A) :
    f [a] ∈ Bucket k d h (g a + δ) := by
  apply bucket_iff.mpr
  intro b hb
  have hp : h b ≡ g a + δ [ZMOD 2] := by simpa [degree] using hf [a] b hb
  cases d <;> simp only [step,Int.ModEq] at hp ⊢ <;> omega

theorem Parity.unary_sieve (hf : Parity g h δ f) (d : Bool) (n : ℤ)
    (x : Letters k A) :
    sieve k d h (n+δ) (unary f x) = unary f (sieve k d g n x) := by
  have e : (sieve k d h (n+δ)).comp (unary f) = (unary f).comp (sieve k d g n) := by
    apply Finsupp.lhom_ext
    intro a r
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,map_smul,map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, unary_single]
    change _ = unary f (Finsupp.filter (fun x => g x ≡ n [ZMOD step d]) (Finsupp.single a 1))
    by_cases ha : g a ≡ n [ZMOD step d]
    · rw [Finsupp.filter_single_of_pos (fun x => g x ≡ n [ZMOD step d]) (a:=a) ha, unary_single]
      apply sieve_id
      apply bucket_iff.mpr
      intro b hb
      exact (bucket_iff.mp (hf.residue d a) b hb).trans (ha.add_right δ)
    · rw [Finsupp.filter_single_of_neg (fun x => g x ≡ n [ZMOD step d]) (a:=a) ha, map_zero]
      ext b
      rw [sieve_apply, Finsupp.zero_apply]
      split
      · rename_i hn
        by_contra e
        have hc := bucket_iff.mp (hf.residue d a) b (Finsupp.mem_support_iff.mpr e)
        exact ha (Int.ModEq.add_right_cancel' δ (hc.symm.trans hn))
      · rfl
  exact LinearMap.congr_fun e x

#print axioms Parity.unary_sieve
end HigherReconstruction.Characteristic.Unfold
