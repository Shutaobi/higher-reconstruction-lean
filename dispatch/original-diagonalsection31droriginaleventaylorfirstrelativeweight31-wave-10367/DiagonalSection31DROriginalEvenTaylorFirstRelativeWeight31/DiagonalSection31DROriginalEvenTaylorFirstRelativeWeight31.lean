import HigherReconstruction.OddRoofDRSelected

/-! The first algebraic step of the even Taylor π₀ reflection proof.
Here the target residual is one weight higher, not zero: the signed
first map detects boundaries and lifts cycles modulo the next *actual*
positive tail. No comparison of MC paths is assumed or concluded. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift

open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} {p r : ℤ}

theorem first_detect_mod_next_tail31 (T : Series P W) (hq : Cut.TailQuasi P W T.first)
    (hr : 1 ≤ r) {x : LP k I} {b : Arrays P}
    (hx : x ∈ Weight.space k I W p r) (hb : b ∈ tail P .even (W:ℤ) r (p-1))
    (h : T.first p x - dAt P .even (p-1) b ∈ tail P .even (W:ℤ) (r+1) p) :
    x ∈ Weight.space k I W p (r+1) := by
  have h1 : r ≤ r+1 := by omega
  have hr' : 1 ≤ r+1 := hr.trans h1
  have hsq : dAt P .even p (dAt P .even (p-1) b) = 0 := by
    simpa only [sub_add_cancel] using tail_square P hb
  have hz : dAt P .even p (T.first p x - dAt P .even (p-1) b) = 0 := by
    rw [map_sub, (hq.closed hr hx).2, hsq, sub_zero]
  obtain ⟨y,hy,c,hc,he⟩ := hq.lift hr' h hz
  have hy' : y ∈ Weight.space k I W p r := Weight.space_mono h1 hy
  have hs : x-y ∈ Weight.space k I W p r := (Weight.space k I W p r).sub_mem hx hy'
  have hb' : b+c ∈ tail P .even (W:ℤ) r (p-1) :=
    (tail P .even (W:ℤ) r (p-1)).add_mem hb (tail_mono P h1 hc)
  obtain ⟨U,hU⟩ := T.first_restrict p
  have hx' : T.first p x = T.first p y + dAt P .even (p-1) c + dAt P .even (p-1) b :=
    sub_eq_iff_eq_add.mp he.symm
  have e : T.first p (x-y) = dAt P .even (p-1) (b+c) := by
    calc
      T.first p (x-y) = U (x-y) := (hU _ (Weight.space_mono hr hs)).symm
      _ = U x - U y := map_sub U x y
      _ = T.first p x - T.first p y :=
        congrArg₂ (· - ·) (hU x (Weight.space_mono hr hx)) (hU y (Weight.space_mono hr hy'))
      _ = dAt P .even (p-1) (b+c) := by rw [hx', map_add]; abel
  have eq : x = y := sub_eq_zero.mp (hq.detect hr hs hb' e)
  rw [eq]
  exact hy

theorem first_lift_mod_next_tail31 (T : Series P W) (hq : Cut.TailQuasi P W T.first)
    (hr : 1 ≤ r) {y : Arrays P} (hy : y ∈ tail P .even (W:ℤ) r p)
    (hd : dAt P .even p y ∈ tail P .even (W:ℤ) (r+1) (p+1)) :
    ∃ x ∈ Weight.space k I W p r, ∃ c ∈ tail P .even (W:ℤ) r (p-1),
      y - (T.first p x + dAt P .even (p-1) c) ∈ tail P .even (W:ℤ) (r+1) p := by
  have h1 : r ≤ r+1 := by omega
  have hr' : 1 ≤ r+1 := hr.trans h1
  obtain ⟨a,ha,b,hb,he⟩ := hq.lift hr' hd (tail_square P hy)
  rw [add_sub_cancel_right] at hb he
  have hab : y-b ∈ tail P .even (W:ℤ) r p :=
    (tail P .even (W:ℤ) r p).sub_mem hy (tail_mono P h1 hb)
  have hprim : T.first (p+1) a = dAt P .even p (y-b) := by
    rw [map_sub]
    exact eq_sub_iff_add_eq.mpr he
  have hb' : y-b ∈ tail P .even (W:ℤ) r (p+1-1) := by
    rwa [add_sub_cancel_right]
  have e : T.first (p+1) a = dAt P .even (p+1-1) (y-b) := by
    rwa [add_sub_cancel_right]
  have eq : a = 0 := hq.detect hr (Weight.space_mono h1 ha) hb' e
  obtain ⟨U,hU⟩ := T.first_restrict (p+1)
  have hzero : T.first (p+1) 0 = 0 :=
    (hU 0 (Submodule.zero_mem _)).symm.trans (map_zero U)
  rw [eq,hzero,zero_add] at he
  have hz : dAt P .even p (y-b) = 0 := by
    rw [map_sub,he,sub_self]
  obtain ⟨x,hx,c,hc,hxc⟩ := hq.lift hr hab hz
  refine ⟨x,hx,c,hc,?_⟩
  rwa [hxc, sub_sub_cancel]

#print axioms first_detect_mod_next_tail31
#print axioms first_lift_mod_next_tail31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
