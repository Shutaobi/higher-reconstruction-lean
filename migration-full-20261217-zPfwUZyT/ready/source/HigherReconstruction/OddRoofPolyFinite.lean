import HigherReconstruction.OddRoofPolyBlock
/-! In fixed shifted degree and weight there are only finitely many
allowed keys. The numerical bound treats the Euler coordinate as a
derivation (arity contribution), not as an extra exterior generator
of the input algebra. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] {W : ℕ} {d c : ℤ}

theorem counting (W : ℕ) (j : Key I) :
    wt W j + (W:ℤ)*(deg j.s j.r + 1) =
      ((W:ℤ)-1)*(j.e.degree : ℤ) + j.s.card + ((W:ℤ)-1)*eta j.s := by
  unfold wt weight deg theta
  ring

theorem count_bound (hW : 1 < W) {j : Key I}
    (hj : Fits d (fun i => wt W i = c) j) :
    j.e.degree ≤ (c + (W:ℤ)*(d+1)).toNat := by
  have he : 0 ≤ eta j.s := by unfold eta; split <;> omega
  have hw : 1 ≤ (W:ℤ)-1 := by omega
  have h₁ := mul_nonneg (by omega : 0 ≤ (W:ℤ)-1) he
  have h₂ := mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg j.e.degree)
  rw [one_mul] at h₂
  have h := counting W j
  have hn : wt W j = c := hj.2
  rw [hj.1,hn] at h
  omega

variable [Fintype I]

theorem finite_keys (hW : 1 < W) :
    Finite {j : Key I // Fits d (fun i => wt W i = c) j} := by
  let n := (c + (W:ℤ)*(d+1)).toNat
  letI : Finite {e : I →₀ ℕ // e.degree ≤ n} := (Finsupp.finite_of_degree_le n).to_subtype
  let f : {j : Key I // Fits d (fun i => wt W i = c) j} →
      Finset (Option I) × {e : I →₀ ℕ // e.degree ≤ n} :=
    fun j => (j.val.s,⟨j.val.e,count_bound hW j.property⟩)
  apply Finite.of_injective f
  intro x y he
  have hs : x.val.s = y.val.s := congrArg Prod.fst he
  have he' : x.val.e = y.val.e := congrArg Subtype.val (congrArg Prod.snd he)
  have hr : x.val.r = y.val.r := by
    rw [exponent_unique x.property.1,exponent_unique y.property.1,hs]
  apply Subtype.ext
  obtain ⟨⟨s,r,e⟩,hx⟩ := x
  obtain ⟨⟨t,l,a⟩,hy⟩ := y
  change s = t at hs
  change e = a at he'
  change r = l at hr
  subst t a l
  rfl

theorem finite_piece (hW : 1 < W) : Module.Finite k (slice k I W d c) := by
  letI := finite_keys (I:=I) (d:=d) (c:=c) hW
  exact Module.Finite.of_surjective
    (coordinates k d (fun i : Key I => wt W i = c)).symm.toLinearMap
    (coordinates k d (fun i : Key I => wt W i = c)).symm.surjective

#print axioms counting
#print axioms count_bound
#print axioms finite_keys
#print axioms finite_piece
end HigherReconstruction.OddRoof.DiscChart.Weight
