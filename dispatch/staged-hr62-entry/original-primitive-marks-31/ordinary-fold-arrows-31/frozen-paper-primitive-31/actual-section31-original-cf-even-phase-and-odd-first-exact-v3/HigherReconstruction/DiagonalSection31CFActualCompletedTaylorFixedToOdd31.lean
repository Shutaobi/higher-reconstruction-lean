import HigherReconstruction.DiagonalSection31CFActualFixedCompletedTaylorData31

/-! The same original completed Taylor rule, now viewed in the whole
normalized odd E₁ target. Every-tail quasi-isomorphism uses the checked
fixed inclusion; no claim that any cochain lies in the fixed subcomplex. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarMarked
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

structure OddFirstQuasi31 (P : Palette k I) (W : ℕ) (U : ℤ → HigherReconstruction.ContactFormal.Series.Poly k I → Arrays P) : Prop where
  closed : ∀ {r p x}, 1 ≤ r → x ∈ Weight.space k I W p r →
    U p x ∈ tail P .odd W r p ∧ dAt P .odd p (U p x) = 0
  lift : ∀ {r p y}, 1 ≤ r → y ∈ tail P .odd W r p → dAt P .odd p y = 0 →
    ∃ x ∈ Weight.space k I W p r, ∃ b ∈ tail P .odd W r (p-1),
      U p x + dAt P .odd (p-1) b = y
  detect : ∀ {r p x b}, 1 ≤ r → x ∈ Weight.space k I W p r →
    b ∈ tail P .odd W r (p-1) → U p x = dAt P .odd (p-1) b → x = 0

theorem FixedCompletedTaylorData31.oddFirst (T : FixedCompletedTaylorData31 P o W) :
    OddFirstQuasi31 P W (fun p x => T.U [(p,x)]) := by
  constructor
  · intro r p x hr hx
    obtain ⟨h₁,h₂⟩ := T.first.closed hr hx
    exact ⟨tail_include P h₁,h₂⟩
  · intro r p y hr hy hz
    let Q := fixed_every_tail P (W:ℤ) r
    obtain ⟨z,hz₁,hz₂,b,hb,hR⟩ := Q.surj hy hz
    change dAt P .odd (p-1) b = y-z at hR
    obtain ⟨x,hx,t,ht,he⟩ := T.first.lift hr hz₁ hz₂
    refine ⟨x,hx,t+b,(tail P .odd _ _ _).add_mem (tail_include P ht) hb,?_⟩
    rw [map_add,hR]
    change T.U [(p,x)] + (dAt P .fixed (p-1) t + (y-z)) = y
    rw [← add_assoc,he]
    abel
  · intro r p x b hr hx hb h
    obtain ⟨h₁,h₂⟩ := T.first.closed hr hx
    let Q := fixed_every_tail P (W:ℤ) r
    have he : dAt P .odd (p-1) b = (LinearMap.id : Module.End k (Arrays P)) (T.U [(p,x)]) := h.symm
    obtain ⟨c,hc,hd⟩ := Q.inj h₁ h₂ hb he
    exact T.first.detect hr hx hc hd.symm

theorem FixedCompletedTaylorData31.oddEstimate (T : FixedCompletedTaylorData31 P o W)
    {r : ℤ} {u : Word k I} (h : Bound W r u) : T.U u ∈ tail P .odd (W:ℤ) r (out u) :=
  tail_include P (T.estimate h)

#print axioms FixedCompletedTaylorData31.oddFirst
#print axioms FixedCompletedTaylorData31.oddEstimate
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
