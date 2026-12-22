import HigherReconstruction.OddRoofPolyStream
/-! Polynomial intervals are polynomial at every weight quotient, not
necessarily polynomial with any global degree bound. Here the inverse
limit uses the actual compatible families of finite polynomials. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] {W : ℕ} {d : ℤ}

abbrev Terms (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) (m : ℕ) := ℕ →₀ Trunc k I W d m

abbrev compatiblePolys (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) :=
  {x : (m : ℕ) → Terms k I W d m // ∀ n m b (h : m ≤ b), drop h (x b n) = x m n}

theorem mod_zero (x : Pos k I W d) (m : ℕ) :
    window k I W d m x = 0 ↔ x.val ∈ space k I W d ((m:ℤ)+1) :=
  by
    change _ ↔ x ∈ layer k I W d m
    rw [window_ker,LinearMap.mem_ker]

def polyAt (x : coeffSpace k I W d) (m : ℕ) : Terms k I W d m :=
  Finsupp.onFinset (Finset.range (Classical.choose ((show Stream W d x.val from x.property).tends m)))
    (fun n => window k I W d m ⟨x.val n,(show Stream W d x.val from x.property).pos n⟩) (by
      intro n hn
      apply Finset.mem_range.mpr
      by_contra! h
      exact hn ((mod_zero _ _).mpr (Classical.choose_spec ((show Stream W d x.val from x.property).tends m) n h)))

theorem polyAt_eval (x : coeffSpace k I W d) (m n : ℕ) :
    polyAt x m n = window k I W d m ⟨x.val n,(show Stream W d x.val from x.property).pos n⟩ := rfl

def toPolys (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ)
    (x : coeffSpace k I W d) : compatiblePolys k I W d :=
  ⟨polyAt x,fun _ _ _ _ => rfl⟩

theorem poly_injective : Function.Injective (toPolys k I W d) := by
  intro x y h
  apply Subtype.ext
  funext n
  let a : Pos k I W d := ⟨x.val n,(show Stream W d x.val from x.property).pos n⟩
  let b : Pos k I W d := ⟨y.val n,(show Stream W d y.val from y.property).pos n⟩
  have e : toLimit k I W d a = toLimit k I W d b := by
    apply Subtype.ext
    funext m
    exact congrArg (fun r : compatiblePolys k I W d => r.val m n) h
  exact congrArg Subtype.val (toLimit_injective e)

theorem poly_surjective : Function.Surjective (toPolys k I W d) := by
  intro y
  have h (n : ℕ) : ∃ x : Pos k I W d, ∀ m, window k I W d m x = y.val m n := by
    obtain ⟨x,hx⟩ := toLimit_surjective (k:=k) (I:=I) (W:=W) (d:=d)
      ⟨fun m => y.val m n,y.property n⟩
    exact ⟨x,fun m => congrFun (congrArg Subtype.val hx) m⟩
  choose x hx using h
  have t : Stream W d (fun n => (x n).val) := by
    refine ⟨fun n => (x n).property,fun m => ?_⟩
    refine ⟨(y.val m).support.sup id + 1,fun n hn => ?_⟩
    apply (mod_zero (x n) m).mp
    rw [hx]
    by_contra ne
    have e : n ≤ (y.val m).support.sup id := Finset.le_sup (f:=id) (Finsupp.mem_support_iff.mpr ne)
    omega
  refine ⟨⟨_,t⟩,Subtype.ext ?_⟩
  funext m
  apply Finsupp.ext
  exact fun n => hx n m

def polynomial_limit (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) :
    coeffSpace k I W d ≃ compatiblePolys k I W d :=
  Equiv.ofBijective (toPolys k I W d) ⟨poly_injective,poly_surjective⟩

#print axioms polyAt_eval
#print axioms poly_injective
#print axioms poly_surjective
#print axioms polynomial_limit

end HigherReconstruction.OddRoof.DiscChart.Weight
