import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoEntry

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

def wordLengthProjection (q : ℤ) (n : ℕ) :
    Word k K A B q →ₗ[k] (block k K A n B q : Type (u+1)) :=
  DirectSum.component k ℕ (fun j => (block k K A j B q : Type (u+1))) n

private theorem wlp_self (q : ℤ) (n : ℕ) (z : (block k K A n B q : Type (u+1))) :
    wordLengthProjection k K q n (wordIn k K n q z) = z :=
  DirectSum.component.lof_self k _ _

private theorem wlp_ne (q : ℤ) {n m : ℕ} (h : n ≠ m)
    (z : (block k K A n B q : Type (u+1))) :
    wordLengthProjection k K q m (wordIn k K n q z) = 0 := by
  rw [wordLengthProjection, wordIn, DirectSum.component.of, dif_neg h]

private theorem twoIn_proj0 (q : ℤ) (w : TwoWord k K (A:=A) (B:=B) q) :
    wordLengthProjection k K q 0 (twoIn k K q w) = w.1.1 := by
  simp only [twoIn, lowIn, map_add, wlp_self,
    wlp_ne k K q (show (1 : ℕ) ≠ 0 by decide),
    wlp_ne k K q (show (2 : ℕ) ≠ 0 by decide), add_zero]

private theorem twoIn_proj1 (q : ℤ) (w : TwoWord k K (A:=A) (B:=B) q) :
    wordLengthProjection k K q 1 (twoIn k K q w) = w.1.2 := by
  simp only [twoIn, lowIn, map_add, wlp_self,
    wlp_ne k K q (show (0 : ℕ) ≠ 1 by decide),
    wlp_ne k K q (show (2 : ℕ) ≠ 1 by decide), zero_add, add_zero]

private theorem twoIn_proj2 (q : ℤ) (w : TwoWord k K (A:=A) (B:=B) q) :
    wordLengthProjection k K q 2 (twoIn k K q w) = w.2 := by
  simp only [twoIn, lowIn, map_add, wlp_self,
    wlp_ne k K q (show (0 : ℕ) ≠ 2 by decide),
    wlp_ne k K q (show (1 : ℕ) ≠ 2 by decide), add_zero, zero_add]

private theorem twoIn_proj_gt (q : ℤ) (n : ℕ) (h : 2 < n)
    (w : TwoWord k K (A:=A) (B:=B) q) :
    wordLengthProjection k K q n (twoIn k K q w) = 0 := by
  have h0 : (0 : ℕ) ≠ n := by omega
  have h1 : (1 : ℕ) ≠ n := by omega
  have h2 : (2 : ℕ) ≠ n := by omega
  simp only [twoIn, lowIn, map_add, wlp_ne k K q h0,
    wlp_ne k K q h1, wlp_ne k K q h2, add_zero]

def twoOut (q : ℤ) (v : Word k K A B q) : TwoWord k K (A:=A) (B:=B) q :=
  ((wordLengthProjection k K q 0 v, wordLengthProjection k K q 1 v),
    wordLengthProjection k K q 2 v)

theorem twoOut_twoIn (q : ℤ) (w : TwoWord k K (A:=A) (B:=B) q) :
    twoOut k K q (twoIn k K q w) = w :=
  Prod.ext (Prod.ext (twoIn_proj0 k K q w) (twoIn_proj1 k K q w)) (twoIn_proj2 k K q w)

theorem twoIn_injective (q : ℤ) : Function.Injective (twoIn k K (A:=A) (B:=B) q) := by
  intro w z h
  exact (twoOut_twoIn k K q w).symm.trans
    ((congrArg (twoOut k K (A:=A) (B:=B) q) h).trans (twoOut_twoIn k K q z))

theorem twoIn_range_iff (q : ℤ) (v : Word k K A B q) :
    v ∈ Set.range (twoIn k K (A:=A) (B:=B) q) ↔
      ∀ n : ℕ, 2 < n → wordLengthProjection k K q n v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact fun n h => twoIn_proj_gt k K q n h w
  · intro h
    let w := twoOut k K q v
    refine ⟨w, ?_⟩
    apply DirectSum.ext_component k
    intro n
    change wordLengthProjection k K q n (twoIn k K q w) = wordLengthProjection k K q n v
    cases n with
    | zero => exact twoIn_proj0 k K q w
    | succ n =>
      cases n with
      | zero => exact twoIn_proj1 k K q w
      | succ n =>
        cases n with
        | zero => exact twoIn_proj2 k K q w
        | succ n =>
          have hn : 2 < n.succ.succ.succ := by omega
          exact (twoIn_proj_gt k K q _ hn w).trans (h _ hn).symm

#print axioms twoIn_injective
#print axioms twoIn_range_iff
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
