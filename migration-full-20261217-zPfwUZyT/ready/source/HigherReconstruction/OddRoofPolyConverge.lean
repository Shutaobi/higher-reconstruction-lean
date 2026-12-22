import HigherReconstruction.OddRoofPolyStream
/-! Actual time-one endpoint in the inverse limit. Equality in the
limit is equivalent to eventually exact equality of all low weights.
No finite upper bound for the degrees in t is assumed. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] {W : ℕ} {d s : ℤ}
  {f t : Poly k I} {a₀ : ℕ → Poly k I}

def Reaches (W : ℕ) (d : ℤ) (a : ℕ → Poly k I) (f : Poly k I) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, f - ∑ i ∈ Finset.range n, a i ∈ space k I W d ((m:ℤ)+1)

theorem partial_mem (h : Stream W d a₀) (m : ℕ) :
    ∑ i ∈ Finset.range m, a₀ i ∈ Pos k I W d :=
  (Pos k I W d).sum_mem (fun i _ => h.pos i)

theorem partial_diff {a : ℕ → Poly k I} {m n : ℕ} (h : ∀ i ≥ m, a i ∈ space k I W d s)
    (hmn : m ≤ n) :
    (∑ i ∈ Finset.range n, a i) - (∑ i ∈ Finset.range m, a i) ∈ space k I W d s := by
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono hmn)]
  apply Submodule.sum_mem
  intro i hi
  exact h i (not_lt.mp (fun e => (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr e)))



theorem reaches_unique (hf : Reaches W d a₀ f) (ht : Reaches W d a₀ t) : f = t := by
  apply sub_eq_zero.mp
  apply separated (W:=W) (d:=d)
  intro m
  obtain ⟨u,hu⟩ := hf m
  obtain ⟨v,hv⟩ := ht m
  have e := (space k I W d ((m:ℤ)+1)).sub_mem
    (hu _ (le_max_left u v)) (hv _ (le_max_right u v))
  rwa [sub_sub_sub_cancel_right] at e

theorem reaches_exists (h : Stream W d a₀) :
    ∃ v ∈ Pos k I W d, Reaches W d a₀ v := by
  choose N hN using h.tends
  let x : ℕ → Pos k I W d := fun m => ⟨_,partial_mem h (N m)⟩
  have hc : ∀ m n : ℕ, m ≤ n → x n - x m ∈ layer k I W d m := by
    intro m n hmn
    change (∑ i ∈ Finset.range (N n), a₀ i) - (∑ i ∈ Finset.range (N m), a₀ i)
      ∈ space k I W d ((m:ℤ)+1)
    rcases le_total (N m) (N n) with h₁ | h₁
    · exact partial_diff (hN m) h₁
    · rw [← neg_sub]
      exact Submodule.neg_mem _ (space_mono (show (m:ℤ)+1 ≤ n+1 by omega)
        (partial_diff (hN n) h₁))
  obtain ⟨v,hv⟩ := realize_representatives x hc
  refine ⟨v.val,v.property,fun m => ⟨N m,fun n hn => ?_⟩⟩
  have e : v.val - (∑ i ∈ Finset.range (N m), a₀ i) ∈ space k I W d ((m:ℤ)+1) := hv m
  have t := (space k I W d ((m:ℤ)+1)).sub_mem e (partial_diff (hN m) hn)
  rwa [sub_sub_sub_cancel_right] at t

def atOne (x : coeffSpace k I W d) : Poly k I :=
  Classical.choose (reaches_exists (W:=W) (d:=d) (a₀:=x.val) x.property)

theorem atOne_spec (x : coeffSpace k I W d) :
    atOne x ∈ Pos k I W d ∧ Reaches W d x.val (atOne x) :=
  Classical.choose_spec (reaches_exists (W:=W) (d:=d) (a₀:=x.val) x.property)

theorem reaches_iff (ha : Stream W d a₀) :
    Reaches W d a₀ f ↔ AtOne W a₀ f := by
  constructor
  · intro h c
    obtain ⟨n,hn⟩ := h c.toNat
    refine ⟨n,fun i hi => ?_⟩
    have t := space_mono (show c ≤ (c.toNat : ℤ)+1 by omega) (hn (i+1) (by omega))
    have u := (space k I W d c).neg_mem t
    rw [neg_sub] at u
    exact (mem_space.mp u).2
  · intro h
    have hg : Grade d f := by
      intro s r hs
      by_contra hdeg
      apply hs
      apply MvPowerSeries.ext
      intro e
      rw [map_zero]
      obtain ⟨N,hN⟩ := h (weight W s r e.degree+1)
      have ht := hN N le_rfl
      have e0 : (valueAtOne a₀ N s) r = 0 :=
        Classical.byContradiction fun hn =>
          hdeg ((mem_space.mp (partial_mem ha (N+1))).1 s r hn)
      by_contra he
      have he' : coeff e (((valueAtOne a₀ N-f) s) r) ≠ 0 := by
        rw [Pi.sub_apply,Finsupp.sub_apply,e0,zero_sub,map_neg,neg_ne_zero]
        exact he
      have hw := ht s r e he'
      omega
    intro m
    obtain ⟨N,hN⟩ := h ((m:ℤ)+1)
    refine ⟨N+1,fun n hn => ?_⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [← neg_sub]
    apply Submodule.neg_mem
    apply mem_space.mpr
    refine ⟨?_,hN t (by omega)⟩
    intro s r he
    by_contra hn
    have z : ((∑ i ∈ Finset.range (t+1), a₀ i) s) r = 0 :=
      Classical.byContradiction fun h => hn ((mem_space.mp (partial_mem ha (t+1))).1 s r h)
    have q : (f s) r = 0 := Classical.byContradiction fun h => hn (hg s r h)
    exact he (by rw [Pi.sub_apply,Finsupp.sub_apply,z,q,sub_zero])

theorem endpoint (h : Time W d a₀) :
    ∃! f, AtOne W a₀ f := by
  have ha := stream_iff.mpr h
  obtain ⟨q,_,hq⟩ := reaches_exists ha
  exact ⟨q,(reaches_iff ha).mp hq,fun _ t => reaches_unique ((reaches_iff ha).mpr t) hq⟩

#print axioms reaches_iff
#print axioms endpoint
#print axioms partial_diff
#print axioms reaches_unique
#print axioms reaches_exists
#print axioms atOne_spec

end HigherReconstruction.OddRoof.DiscChart.Weight
