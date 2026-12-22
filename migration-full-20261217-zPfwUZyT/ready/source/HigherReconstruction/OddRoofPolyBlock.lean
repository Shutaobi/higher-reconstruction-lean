import HigherReconstruction.OddRoofPolyFrame
/-! The positive and exact-weight submodules, as honest submodules
of the formal Laurent polyvectors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I]

def wt (W : ℕ) (j : Key I) : ℤ := weight W j.s j.r j.e.degree

abbrev space (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d c : ℤ) :=
  block k d (fun j : Key I => c ≤ wt W j)

abbrev slice (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d c : ℤ) :=
  block k d (fun j : Key I => wt W j = c)

variable {W : ℕ} {d c b : ℤ} {p : Poly k I}

theorem mem_space : p ∈ space k I W d c ↔ Grade d p ∧ Tail W c p := by
  constructor
  · intro h
    constructor
    · intro s r hn
      by_contra bad
      apply hn
      apply MvPowerSeries.ext
      intro e
      rw [map_zero]
      exact h ⟨s,r,e⟩ (fun he => bad he.1)
    · intro s r e he
      exact (fits (S:=fun j : Key I => c ≤ wt W j) (d:=d) ⟨_,h⟩ ⟨s,r,e⟩ he).2
  · intro h j hj
    by_contra he
    exact hj ⟨h.1 j.s j.r (fun hz => he (by rw [entry_apply,hz,map_zero])),
      h.2 j.s j.r j.e he⟩

theorem space_mono (h : c ≤ b) : space k I W d b ≤ space k I W d c := by
  intro f hf
  obtain ⟨a,t⟩ := mem_space.mp hf
  exact mem_space.mpr ⟨a,fun s r e he => h.trans (t s r e he)⟩

theorem high_zero (hp : p ∈ space k I W d c) {j : Key I} (h : wt W j < c) :
    entry j p = 0 := hp j (fun a => h.not_ge a.2)

theorem low_iff (hp : p ∈ space k I W d b) :
    p ∈ space k I W d c ↔ ∀ j, wt W j < c → entry j p = 0 := by
  refine ⟨fun h _ he => high_zero h he,fun h j hj => ?_⟩
  by_cases e : deg j.s j.r = d
  · exact h j (lt_of_not_ge fun t => hj ⟨e,t⟩)
  exact hp j (fun t => e t.1)

theorem separated (h : ∀ m : ℕ, p ∈ space k I W d ((m : ℤ)+1)) : p = 0 := by
  apply ext
  intro j
  rw [map_zero]
  exact high_zero (h (wt W j).toNat) (by omega)

omit [DecidableEq I] in
theorem key_ext {S : Key I → Prop} {x y : block k d S}
    (h : ∀ j, Fits d S j → entry j x.val = entry j y.val) : x = y := by
  apply Subtype.ext
  apply ext
  intro j
  by_cases hf : Fits d S j
  · exact h j hf
  rw [x.property j hf,y.property j hf]

omit [DecidableEq I] in
theorem realize {S : Key I → Prop} (v : Key I → k) :
    ∃ x : block k d S, ∀ j, Fits d S j → entry j x.val = v j := by
  obtain ⟨x,hx⟩ := (coordinates k d S).surjective (fun j => v j.val)
  exact ⟨x,fun j hj => congrFun hx ⟨j,hj⟩⟩

#print axioms mem_space
#print axioms space_mono
#print axioms high_zero
#print axioms low_iff
#print axioms separated
#print axioms key_ext
#print axioms realize
end HigherReconstruction.OddRoof.DiscChart.Weight
