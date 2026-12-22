import HigherReconstruction.OddRoofPolyBlock
import HigherReconstruction.DiagonalNormalCell
import Mathlib.Data.Finset.Option
/-! Sort the repeated contraction inputs into a divided word cell,
reserving one (and only one) Euler input. The output period compensates
for that Euler factor. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open Finset MvPowerSeries
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
variable {k I : Type} [Field k] 
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.Series (Poly)
variable [Fintype I] [DecidableEq I] {n : ℕ}


abbrev Slot (I : Type) [Fintype I] := (Σ n : ℕ, Cell I n) × ℤ × Finset I

def tag (c : ℕ) (T : Finset I) : Finset (Option I) :=
  if c=0 then T.map Function.Embedding.some else T.insertNone

omit [Fintype I] [DecidableEq I] in
theorem tag_erase (c : ℕ) (T : Finset I) : (tag c T).eraseNone = T := by
  rw [tag];split <;> simp

omit [Fintype I] in
theorem tag_eta (c : ℕ) (T : Finset I) (h : c ≤ 1) : eta (tag c T) = (c:ℤ) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl|rfl <;> simp [eta,tag]

omit [Fintype I] in
theorem eta_tag (S : Finset (Option I)) : tag (eta S).toNat S.eraseNone = S := by
  by_cases h : none ∈ S
  · simp [eta,h,tag,Finset.insertNone_eraseNone,Finset.insert_eq_of_mem]
  simp [eta,h,tag,Finset.map_some_eraseNone,Finset.erase_eq_of_notMem]

omit [Fintype I] [DecidableEq I] in
theorem tag_size (c : ℕ) (T : Finset I) (h : c ≤ 1) :
    (tag c T).card = T.card + c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl|rfl <;> simp [tag]

def idx (m : Cell I n) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m.count (some i))

omit [DecidableEq I] in
theorem idx_apply (m : Cell I n) (i : I) : idx m i = m.count (some i) :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j => m.count (some j))) i

omit [DecidableEq I] in
theorem idx_size (m : Cell I n) : (idx m).degree + m.count none = n := by
  have a := m.size
  rw [Fintype.sum_option] at a
  rw [Finsupp.degree_eq_sum]
  simp only [idx_apply]
  omega

def key (m : Cell I n) (b : ℤ × Finset I) : Key I :=
  ⟨tag (m.count none) b.2,b.1 - (m.count none:ℤ),idx m⟩

def α (m : Cell I n) (b : ℤ × Finset I) : ℤ := (b.2.card:ℤ) - n + (m.count none:ℤ)

omit [DecidableEq I] in
theorem key_deg (m : Cell I n) (b : ℤ × Finset I) :
    deg (key m b).s (key m b).r = 2*b.1 + b.2.card - m.count none - 1 := by
  rw [key,deg,tag_size _ _ m.once]
  dsimp only
  omega

theorem key_arity (m : Cell I n) (b : ℤ × Finset I) :
    arity (key m b).s (key m b).e.degree = n := by
  rw [key,arity,tag_eta _ _ m.once]
  exact_mod_cast idx_size m

theorem key_change (m : Cell I n) (b : ℤ × Finset I) :
    exteriorChange (key m b).s (key m b).e.degree = α m b := by
  rw [key,exteriorChange,theta,tag_size _ _ m.once,tag_eta _ _ m.once,α]
  dsimp only
  have h := idx_size m
  omega

theorem key_weight (W : ℕ) (m : Cell I n) (b : ℤ × Finset I) {d : ℤ}
    (h : deg (key m b).s (key m b).r = d - 1) :
    wt W (key m b) = -(W:ℤ)*(d-(n:ℤ)) + α m b := by
  rw [wt,convention,h,key_arity,key_change]
  ring

def decode (u : Slot I) : Key I := key u.1.2 u.2

theorem decode_injective : Function.Injective (decode (I:=I)) := by
  rintro ⟨⟨n,m⟩,b⟩ ⟨⟨t,v⟩,c⟩ h
  change key m b = key v c at h
  have r := key_arity m b
  rw [h,key_arity] at r
  have htn : t=n := by exact_mod_cast r
  subst t
  obtain ⟨h₁,h₂,h₃⟩ : tag (m.count none) b.2 = tag (v.count none) c.2 ∧
    b.1 - (m.count none:ℤ) = c.1 - (v.count none:ℤ) ∧ idx m = idx v :=
      ⟨congrArg Key.s h,congrArg Key.r h,congrArg Key.e h⟩
  have hm : m=v := by
    have i := idx_size m
    rw [h₃] at i
    have j := idx_size v
    refine Cell.ext (funext fun a => ?_)
    cases a with
    | none => omega
    | some a => rw [← idx_apply,← idx_apply,h₃]
  subst v
  have e : b = c := Prod.ext (by omega) (by rw [← tag_erase (m.count none) b.2,h₁,tag_erase])
  subst c
  rfl

theorem decode_surjective : Function.Surjective (decode (I:=I)) := by
  intro j
  let c := (eta j.s).toNat
  let m : Cell I (j.e.degree+c) :=
    ⟨fun i => i.elim c j.e,by
      change (eta j.s).toNat ≤ 1
      rw [eta];split <;> decide, by
      rw [Fintype.sum_option]
      change c + ∑ i, j.e i = j.e.degree+c
      rw [← Finsupp.degree_eq_sum,add_comm]⟩
  have hi : idx m = j.e := by
    ext i
    rw [idx_apply]
    rfl
  refine ⟨(⟨_,m⟩,j.r+c,j.s.eraseNone),?_⟩
  change key m (j.r+c,j.s.eraseNone) = _
  simp only [key,hi,show m.count none=c from rfl,add_sub_cancel_right]
  rw [show tag c j.s.eraseNone = j.s from eta_tag j.s]

def decodeEquiv (I : Type) [Fintype I] [DecidableEq I] : Slot I ≃ Key I :=
  Equiv.ofBijective decode ⟨decode_injective,decode_surjective⟩

#print axioms tag_eta
#print axioms key_deg
#print axioms key_arity
#print axioms key_change
#print axioms key_weight
#print axioms decode_injective
#print axioms decode_surjective
#print axioms decodeEquiv
end HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
