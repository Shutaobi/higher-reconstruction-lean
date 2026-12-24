import HigherReconstruction.PaperJoins.Sec033ActualRelativeBucketQuasiFromIntegerFibre

/-! The two residue buckets exhaust the actual parity space. This
converts the exact bucket-level relative quasi comparison into the
existing LeftQuasi condition used by the original parity transfer. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 900000

theorem relativeParity_split33 (g : A→ℤ) (x : Letters k A) :
    sieve k false g 0 x+sieve k false g 1 x=x := by
  ext a
  rw [Finsupp.add_apply,sieve_apply,sieve_apply]
  by_cases h : g a ≡ (0:ℤ) [ZMOD 2]
  · have h' : ¬g a ≡ (1:ℤ) [ZMOD 2] := by
      intro e
      unfold Int.ModEq at h e
      omega
    change (if g a ≡ (0:ℤ) [ZMOD 2] then x a else 0)+
      (if g a ≡ (1:ℤ) [ZMOD 2] then x a else 0)=x a
    rw [if_pos h,if_neg h',add_zero]
  · have h' : g a ≡ (1:ℤ) [ZMOD 2] := by
      unfold Int.ModEq at h ⊢
      omega
    change (if g a ≡ (0:ℤ) [ZMOD 2] then x a else 0)+
      (if g a ≡ (1:ℤ) [ZMOD 2] then x a else 0)=x a
    rw [if_neg h,if_pos h',zero_add]

theorem relativeBucketQuasi_total33 (g : A→ℤ) (h : B→ℤ)
    (f : List A→Letters k B) (r : List B→Letters k B)
    (hf : Parity g h 0 f) (hr : Parity h h 1 r)
    (q : ∀ n,RelativeBucketQuasi33 g h f r n) : LeftQuasi f r := by
  constructor
  · intro x
    rw [←relativeParity_split33 g x,map_add,map_add,
      (q 0).closed _ (sieve_mem false g 0 x),(q 1).closed _ (sieve_mem false g 1 x),add_zero]
  · intro x y eq
    have e (n : ℤ) : unary f (sieve k false g n x)=unary r (sieve k false h (n-1) y) := by
      have H := congrArg (sieve k false h n) eq
      have F := hf.unary_sieve false n x
      have R := hr.unary_sieve false (n-1) y
      rw [add_zero] at F
      rw [sub_add_cancel] at R
      rw [F,R] at H
      exact H
    have e₀ := (q 0).reflect _ (sieve_mem false g 0 x) _
      (sieve_mem false h (0-1) y) (e 0)
    have e₁ := (q 1).reflect _ (sieve_mem false g 1 x) _
      (sieve_mem false h (1-1) y) (e 1)
    rw [←relativeParity_split33 g x,e₀,e₁,add_zero]
  · intro y hy
    have e (n : ℤ) : unary r (sieve k false h n y)=0 := by
      rw [←hr.unary_sieve false n y,hy,map_zero]
    obtain ⟨x₀,_,w₀,_,e₀⟩ := (q 0).onto _ (sieve_mem false h 0 y) (e 0)
    obtain ⟨x₁,_,w₁,_,e₁⟩ := (q 1).onto _ (sieve_mem false h 1 y) (e 1)
    refine ⟨x₀+x₁,w₀+w₁,?_⟩
    calc
      unary f (x₀+x₁) = (sieve k false h 0 y+sieve k false h 1 y)+
          (unary r w₀+unary r w₁) := by rw [map_add,e₀,e₁]; abel
      _ = y+unary r (w₀+w₁) := by rw [relativeParity_split33,map_add]

/-- The actual folded parity quasi hypotheses follow from the genuine
integer unary comparisons on the same relative arrays. -/
theorem relativeFold_leftQuasi33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ)) (r : List (B×ℤ)→Letters k (B×ℤ))
    (fb : RelativePeriodArray33 (factor d) f) (rb : RelativePeriodArray33 (factor d) r)
    (fg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w+0)
    (rg : ∀ w b,b∈(r w).support → wt d h b=degree (wt d h) w+1)
    (rgrade : ∀ n (x : Letters k (B×ℤ)),x∈Fiber k (wt d h) n→
      unary r x∈Fiber k (wt d h) (n+1))
    (q : ∀ n,LevelQuasi (wt d g) (wt d h) f r n) :
    LeftQuasi (relativeFoldArray33 d f) (relativeFoldArray33 d r) :=
  relativeBucketQuasi_total33 _ _ _ _ (relativeFoldArray_parity33 d g h 0 f fg)
    (relativeFoldArray_parity33 d h h 1 r rg)
    (fun n=>relativeBucketQuasi_of_actual33 d g h f r fb rb fg rg rgrade n (q n))

#print axioms relativeParity_split33
#print axioms relativeBucketQuasi_total33
#print axioms relativeFold_leftQuasi33
end HigherReconstruction.Characteristic.Unfold
