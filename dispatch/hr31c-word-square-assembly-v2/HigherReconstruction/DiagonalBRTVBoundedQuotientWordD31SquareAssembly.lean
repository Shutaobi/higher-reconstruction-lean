import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem wordD31_square_of_components
    (hDM : ∀ (n : ℕ) (p : ℤ),
      (internalN k K A n B (p+1)).comp (mergeN k K A n B p) +
        (mergeN k K A n B (p+1)).comp (internalN k K A (n+1) B p) = 0)
    (hMM : ∀ (n : ℕ) (p : ℤ),
      (mergeN k K A n B (p+1)).comp (mergeN k K A (n+1) B p) = 0)
    (q : ℤ) : (wordD31 k K (A:=A) (B:=B) (q+1)).comp (wordD31 k K q) = 0 := by
  classical
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun n : ℕ => (block k K A n B q : Type (u+1)))
  intro n
  apply LinearMap.ext
  intro v
  change wordD31 k K (q+1) (wordD31 k K q (wordIn k K n q v)) = 0
  cases n with
  | zero =>
    have hdd : internalN k K A 0 B (q+1) (internalN k K A 0 B q v) = 0 :=
      LinearMap.congr_fun (internalN_square k K A 0 B q) v
    rw [wordD31_wordIn_zero k K q v,
      wordD31_wordIn_zero k K (q+1) (internalN k K A 0 B q v), hdd, map_zero]
  | succ n =>
    cases n with
    | zero =>
      let dd := internalN k K A 1 B (q+1) (internalN k K A 1 B q v)
      let md := mergeN k K A 0 B (q+1) (internalN k K A 1 B q v)
      let dm := internalN k K A 0 B (q+1) (mergeN k K A 0 B q v)
      have hdd : dd = 0 := LinearMap.congr_fun (internalN_square k K A 1 B q) v
      have hmix : md + dm = 0 := by
        have H : dm + md = 0 := LinearMap.congr_fun (hDM 0 q) v
        exact (add_comm md dm).trans H
      calc
        _ = (wordIn k K 1 ((q+1)+1) dd + wordIn k K 0 ((q+1)+1) md) +
              wordIn k K 0 ((q+1)+1) dm := by
          rw [wordD31_wordIn_succ k K q 0 v, map_add,
            wordD31_wordIn_succ k K (q+1) 0 (internalN k K A 1 B q v),
            wordD31_wordIn_zero k K (q+1) (mergeN k K A 0 B q v)]
        _ = wordIn k K 1 ((q+1)+1) dd + wordIn k K 0 ((q+1)+1) (md+dm) := by
          rw [map_add (wordIn k K (A:=A) (B:=B) 0 ((q+1)+1))]
          exact add_assoc (wordIn k K (A:=A) (B:=B) 1 ((q+1)+1) dd)
            (wordIn k K (A:=A) (B:=B) 0 ((q+1)+1) md)
            (wordIn k K (A:=A) (B:=B) 0 ((q+1)+1) dm)
        _ = _ := by
          rw [hdd, hmix]
          simp only [map_zero, add_zero]
    | succ n =>
      let dd := internalN k K A (n+2) B (q+1) (internalN k K A (n+2) B q v)
      let md := mergeN k K A (n+1) B (q+1) (internalN k K A (n+2) B q v)
      let dm := internalN k K A (n+1) B (q+1) (mergeN k K A (n+1) B q v)
      let mm := mergeN k K A n B (q+1) (mergeN k K A (n+1) B q v)
      have hdd : dd = 0 := LinearMap.congr_fun (internalN_square k K A (n+2) B q) v
      have hmix : md + dm = 0 := by
        have H : dm + md = 0 := LinearMap.congr_fun (hDM (n+1) q) v
        exact (add_comm md dm).trans H
      have hmm : mm = 0 := LinearMap.congr_fun (hMM n q) v
      calc
        _ = (wordIn k K (n+2) ((q+1)+1) dd + wordIn k K (n+1) ((q+1)+1) md) +
            (wordIn k K (n+1) ((q+1)+1) dm + wordIn k K n ((q+1)+1) mm) := by
          rw [wordD31_wordIn_succ k K q (n+1) v, map_add,
            wordD31_wordIn_succ k K (q+1) (n+1) (internalN k K A (n+2) B q v),
            wordD31_wordIn_succ k K (q+1) n (mergeN k K A (n+1) B q v)]
        _ = wordIn k K (n+2) ((q+1)+1) dd + wordIn k K (n+1) ((q+1)+1) (md+dm) +
              wordIn k K n ((q+1)+1) mm := by
          rw [map_add (wordIn k K (A:=A) (B:=B) (n+1) ((q+1)+1))]
          abel
        _ = _ := by
          rw [hdd, hmix, hmm]
          simp only [map_zero, add_zero]

#print axioms wordD31_square_of_components
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
