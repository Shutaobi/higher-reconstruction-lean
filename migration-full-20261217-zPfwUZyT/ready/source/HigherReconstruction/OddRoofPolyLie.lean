import HigherReconstruction.OddRoofPolyJacobiAll
import HigherReconstruction.OddRoofPolyGauge
import HigherReconstruction.OddRoofPolyForms
/-! The complete filtered differential graded Lie algebra on the source.
Its differential is zero. The sign in the MC path equations below
uses the shifted convention of DR (2.20) and (2.21). -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] [Fintype I] [CharZero k]

structure Filtered (k : Type*) [Field k] [CharZero k] (z : Labels I) (W : ℕ) : Prop where
  descending : ∀ {a s r : ℤ}, r ≤ s → space k I W a s ≤ space k I W a r
  first : ∀ a : ℤ, layer k I W a 0 = ⊤
  complete : ∀ a : ℤ, Function.Bijective (toLimit k I W a)
  stable : ∀ {a b s r : ℤ} {x y}, x ∈ space k I W a s → y ∈ space k I W b r →
    br z a b x y ∈ space k I W (a+b) (s+r)
  skew : ∀ a b (x y : Poly k I),
    br z a b x y = -(eps k a b • br z b a y x)
  jacobi : ∀ {a b c : ℤ} {x y v}, x ∈ Pos k I W a → y ∈ Pos k I W b → v ∈ Pos k I W c →
    br z a (b+c) x (br z b c y v) =
      br z (a+b) c (br z a b x y) v + eps k a b • br z b (a+c) y (br z a c x v)
  vertices : ∀ x : Poly k I,
    Point z W x ↔ x ∈ Pos k I W 1 ∧ (2:k)⁻¹ • br z 1 1 x x = 0
  paths : ∀ G F : Poly k I, Nonempty (Step z W G F) ↔
      ∃ a b : ℕ → Poly k I, Time W 1 a ∧ Time W 0 b ∧ a 0 = G ∧ AtOne W a F ∧
        (∀ n, (2:k)⁻¹ • (∑ u ∈ antidiagonal n, br z 1 1 (a u.2) (a u.1)) = 0) ∧
        (∀ n, ((n+1:ℕ):k) • a (n+1) = ∑ u ∈ antidiagonal n, br z 1 0 (a u.2) (b u.1))

theorem actual (k : Type*) [Field k] [CharZero k] (z : Labels I) (W : ℕ) :
    Filtered k z W where
  descending := fun e => space_mono e
  first := fun _ => layer_zero
  complete := fun _ => ⟨toLimit_injective,toLimit_surjective⟩
  stable := fun hx hy => bracket_space z hx hy
  skew := skew z
  jacobi := fun hx hy hv => (jacobi_weighted z hx hy hv).2
  vertices := point_iff z
  paths := fun _ _ => step_iff z

#print axioms actual
end HigherReconstruction.OddRoof.DiscChart.Weight
