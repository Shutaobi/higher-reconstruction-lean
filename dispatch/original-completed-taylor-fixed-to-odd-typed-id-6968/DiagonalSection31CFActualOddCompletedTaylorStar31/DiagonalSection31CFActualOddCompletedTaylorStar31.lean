import HigherReconstruction.DiagonalSection31CFActualCompletedTaylorFixedToOdd31
import HigherReconstruction.OddRoofEvaluate

/-! The original Taylor vertex of the completed fixed/E₁ rule is
the actual adic factorial sum, not an independently chosen graph point. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

def FixedCompletedTaylorData31.pointRow (T : FixedCompletedTaylorData31 P o W)
    (x : HigherReconstruction.ContactFormal.Series.Poly k I) (n : ℕ) : Arrays P :=
  ((Nat.factorial (n+1):k)⁻¹) • T.U (List.replicate (n+1) (1,x))

theorem FixedCompletedTaylorData31.pointRow_tail (T : FixedCompletedTaylorData31 P o W)
    {x : HigherReconstruction.ContactFormal.Series.Poly k I} (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    T.pointRow x n ∈ tail P .fixed (W:ℤ) ((n:ℤ)+1) 1 := by
  have h := T.estimate (Bound.repeat hx (n+1))
  have ho : out (List.replicate (n+1) (1,x)) = 1 := out_repeat x (n+1) []
  rw [ho,Nat.cast_succ] at h
  exact Submodule.smul_mem _ _ h

theorem FixedCompletedTaylorData31.pointRowAdic (T : FixedCompletedTaylorData31 P o W)
    {x : HigherReconstruction.ContactFormal.Series.Poly k I} (hx : x ∈ Weight.Pos k I W 1) :
    Adic P .fixed (W:ℤ) 1 (T.pointRow x) :=
  ⟨fun n => tail_mono P (by omega : (1:ℤ) ≤ n+1) (T.pointRow_tail hx n),
    fun m => ⟨m,fun n hn =>
      tail_mono P (by omega : (m:ℤ)+1 ≤ n+1) (T.pointRow_tail hx n)⟩⟩

def FixedCompletedTaylorData31.star (T : FixedCompletedTaylorData31 P o W)
    (x : HigherReconstruction.ContactFormal.Series.Poly k I) (hx : x ∈ Weight.Pos k I W 1) : Arrays P :=
  atOne P (j:=.fixed) (M:=(W:ℤ)) (p:=1) ⟨T.pointRow x,T.pointRowAdic hx⟩

theorem FixedCompletedTaylorData31.star_is_literal_odd (T : FixedCompletedTaylorData31 P o W)
    (x : HigherReconstruction.ContactFormal.Series.Poly k I) (hx : x ∈ Weight.Pos k I W 1) :
    let hO : Adic P .odd (W:ℤ) 1 (T.pointRow x) :=
      ⟨fun n => tail_include P ((T.pointRowAdic hx).1 n),
        fun m => by
          obtain ⟨N,hN⟩ := (T.pointRowAdic hx).2 m
          exact ⟨N,fun n hn => tail_include P (hN n hn)⟩⟩
    T.star x hx = atOne P (j:=.odd) (M:=(W:ℤ)) (p:=1) ⟨T.pointRow x,hO⟩ := by
  intro hO
  apply reaches_unique P (j:=.odd) (a₀:=T.pointRow x)
  · have h : Reaches P .fixed (W:ℤ) 1 (T.pointRow x) (T.star x hx) :=
      (atOne_spec P ⟨T.pointRow x,T.pointRowAdic hx⟩).2
    intro m
    obtain ⟨N,hN⟩ := h m
    exact ⟨N,fun n hn => tail_include P (hN n hn)⟩
  · exact (atOne_spec P ⟨T.pointRow x,hO⟩).2

#print axioms FixedCompletedTaylorData31.pointRow_tail
#print axioms FixedCompletedTaylorData31.star
#print axioms FixedCompletedTaylorData31.star_is_literal_odd
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
