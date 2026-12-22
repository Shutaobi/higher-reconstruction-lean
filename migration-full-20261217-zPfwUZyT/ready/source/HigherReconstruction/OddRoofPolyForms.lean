import HigherReconstruction.OddRoofPolySimplex
import HigherReconstruction.OddRoofPolyFinite
/-! The interval used by the scalar projection is literally the
inverse limit of a polynomial family at each finite weight window,
with β dτ of coefficient Lie degree zero. Both evaluations are the
actual polynomial evaluations in these windows. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] {W : ℕ} {d : ℤ}

theorem poly_plus (x y : coeffSpace k I W d) (m n : ℕ) :
    polyAt (x+y) m n = polyAt x m n + polyAt y m n :=
  map_add (window k I W d m) (atTime x n) (atTime y n)

theorem poly_smul (c : k) (x : coeffSpace k I W d) (m n : ℕ) :
    polyAt (c • x) m n = c • polyAt x m n :=
  map_smul (window k I W d m) c (atTime x n)

theorem finite_window [Fintype I] (m : ℕ) (hW : 1 < W) :
    Module.Finite k (Trunc k I W d m) := by
  letI : ∀ i : Fin m, Module.Finite k (slice k I W d (1+(i.val:ℤ))) :=
    fun _ => finite_piece hW
  unfold Trunc Window
  infer_instance

abbrev Forms (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) :=
  compatiblePolys k I W 1 × compatiblePolys k I W 0

def readSeries (x : compatiblePolys k I W d) : coeffSpace k I W d :=
  (polynomial_limit k I W d).symm x

@[simp] theorem recover (x : compatiblePolys k I W d) (m : ℕ) :
    polyAt (readSeries x) m = x.val m :=
  congrFun (congrArg Subtype.val ((polynomial_limit k I W d).apply_symm_apply x)) m

@[simp] theorem recover_series (x : coeffSpace k I W d) :
    readSeries (toPolys k I W d x) = x :=
  (polynomial_limit k I W d).symm_apply_apply x

variable [Fintype I] {z : Labels I}

structure FormPath (z : Labels I) (G F : Pos k I W 1) (r : Forms k I W) : Prop where
  zero : ∀ m, window k I W 1 m G = r.1.val m 0
  one : ∀ m, window k I W 1 m F = sumTerms (r.1.val m)
  master : let p := (readSeries r.1).val
           ∀ n s, ∑ u ∈ antidiagonal n, half z (p u.2) (p u.1) s = 0
  gauge : let p := (readSeries r.1).val
          let q := (readSeries r.2).val
          ∀ n s, ((n+1 : ℕ) : k) • p (n+1) s =
            ∑ u ∈ antidiagonal n, schoutenEvenOdd (order z) (p u.2) (q u.1) s

theorem simplexes (G F : Pos k I W 1) :
    Nonempty (Step z W G.val F.val) ↔ ∃ r : Forms k I W, FormPath z G F r := by
  constructor
  · rintro ⟨y⟩
    let x : coeffSpace k I W 1 := ⟨y.p,stream_iff.mpr y.closed⟩
    let t : coeffSpace k I W 0 := ⟨y.q,stream_iff.mpr y.field⟩
    refine ⟨(toPolys k I W 1 x,toPolys k I W 0 t),?_,?_,?_,?_⟩
    · have h : G = atTime x 0 := Subtype.ext y.initial.symm
      rw [h]
      exact evaluate_zero x
    · exact (endpoint_quotients x F).mp y.final
    · simp only [recover_series]
      exact y.master
    · simp only [recover_series]
      exact y.gauge
  · rintro ⟨⟨x,t⟩,h⟩
    refine ⟨⟨(readSeries x).val,(readSeries t).val,stream_iff.mp (readSeries x).property,
      stream_iff.mp (readSeries t).property,h.master,h.gauge,?_,?_⟩⟩
    · have hf : atTime (readSeries x) 0 = G := by
        apply toLimit_injective
        apply Subtype.ext
        funext m
        change window k I W 1 m (atTime (readSeries x) 0) = window k I W 1 m G
        rw [evaluate_zero,recover]
        exact (h.zero m).symm
      exact congrArg Subtype.val hf
    · apply (endpoint_quotients (readSeries x) F).mpr
      intro m
      rw [recover]
      exact h.one m

#print axioms poly_plus
#print axioms poly_smul
#print axioms finite_window
#print axioms recover
#print axioms recover_series
#print axioms simplexes
end HigherReconstruction.OddRoof.DiscChart.Weight
