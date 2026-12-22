import HigherReconstruction.OddRoofComplete

/-! Coefficients in L ⊗̂ k[t]. They are polynomial at every quotient,
not required to be polynomial in one uniform finite degree. We prove
the exact identification with the inverse limit of finite polynomials
by exhibiting compatible lifts coefficientwise. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1300000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}

structure Adic (j : Side) (M p : ℤ) (a : ℕ → Arrays P) : Prop where
  pos : ∀ n, a n ∈ Pos P j M p
  tends : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, a n ∈ tail P j M ((m:ℤ)+1) p

def coeffSpace (j : Side) (M p : ℤ) : Submodule k (ℕ → Arrays P) where
  carrier := {a | Adic P j M p a}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _,fun _ => ⟨0,fun _ _ => Submodule.zero_mem _⟩⟩
  add_mem' := by
    rintro x y ⟨px,hx⟩ ⟨py,hy⟩
    refine ⟨fun n => Submodule.add_mem _ (px n) (py n),fun m => ?_⟩
    obtain ⟨i,hi⟩ := hx m
    obtain ⟨l,hl⟩ := hy m
    exact ⟨max i l,fun n hn =>
      Submodule.add_mem _ (hi n ((le_max_left _ _).trans hn)) (hl n ((le_max_right _ _).trans hn))⟩
  smul_mem' := by
    rintro c x ⟨px,hx⟩
    refine ⟨fun n => Submodule.smul_mem _ c (px n),fun m => ?_⟩
    obtain ⟨i,hi⟩ := hx m
    exact ⟨i,fun n hn => Submodule.smul_mem _ c (hi n hn)⟩

abbrev Poly (j : Side) (M p : ℤ) (m : ℕ) := ℕ →₀ Trunc P j M p m

abbrev compatiblePolys (j : Side) (M p : ℤ) :=
  {x : (m : ℕ) → Poly P j M p m // ∀ n m b (h : m ≤ b),
    Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=p) h) (x b n) = x m n}

theorem mod_zero (x : Pos P j M p) (m : ℕ) :
    (layer P j M p m).mkQ x = 0 ↔ x.val ∈ tail P j M ((m:ℤ)+1) p :=
  Submodule.Quotient.mk_eq_zero _

def polyAt (x : coeffSpace P j M p) (m : ℕ) : Poly P j M p m :=
  Finsupp.onFinset (Finset.range (Classical.choose ((show Adic P j M p x.val from x.property).tends m)))
    (fun n => (layer P j M p m).mkQ ⟨x.val n,(show Adic P j M p x.val from x.property).pos n⟩) (by
      intro n hn
      apply Finset.mem_range.mpr
      by_contra! h
      exact hn ((mod_zero P _ _).mpr (Classical.choose_spec ((show Adic P j M p x.val from x.property).tends m) n h)))

theorem polyAt_eval (x : coeffSpace P j M p) (m n : ℕ) :
    polyAt P x m n = (layer P j M p m).mkQ ⟨x.val n,(show Adic P j M p x.val from x.property).pos n⟩ := rfl

def toPolys (j : Side) (M p : ℤ) (x : coeffSpace P j M p) : compatiblePolys P j M p :=
  ⟨polyAt P x,fun _ _ _ _ => rfl⟩

variable [CharZero k]

theorem poly_injective : Function.Injective (toPolys P j M p) := by
  intro x y h
  apply Subtype.ext
  funext n
  let a : Pos P j M p := ⟨x.val n,(show Adic P j M p x.val from x.property).pos n⟩
  let b : Pos P j M p := ⟨y.val n,(show Adic P j M p y.val from y.property).pos n⟩
  have e : toLimit P j M p a = toLimit P j M p b := by
    apply Subtype.ext
    funext m
    exact congrArg (fun r : compatiblePolys P j M p => r.val m n) h
  exact congrArg Subtype.val (toLimit_injective P e)

theorem poly_surjective : Function.Surjective (toPolys P j M p) := by
  intro y
  have h (n : ℕ) : ∃ x : Pos P j M p, ∀ m, (layer P j M p m).mkQ x = y.val m n := by
    obtain ⟨x,hx⟩ := toLimit_surjective P (j:=j) (M:=M) (p:=p)
      ⟨fun m => y.val m n,y.property n⟩
    exact ⟨x,fun m => congrFun (congrArg Subtype.val hx) m⟩
  choose x hx using h
  have t : Adic P j M p (fun n => (x n).val) := by
    refine ⟨fun n => (x n).property,fun m => ?_⟩
    refine ⟨(y.val m).support.sup id + 1,fun n hn => ?_⟩
    apply (mod_zero P (x n) m).mp
    rw [hx]
    by_contra ne
    have e : n ≤ (y.val m).support.sup id := Finset.le_sup (f:=id) (Finsupp.mem_support_iff.mpr ne)
    omega
  refine ⟨⟨_,t⟩,Subtype.ext ?_⟩
  funext m
  apply Finsupp.ext
  exact fun n => hx n m

def polynomial_limit (j : Side) (M p : ℤ) :
    coeffSpace P j M p ≃ compatiblePolys P j M p :=
  Equiv.ofBijective (toPolys P j M p) ⟨poly_injective P,poly_surjective P⟩

#print axioms polyAt_eval
#print axioms poly_injective
#print axioms poly_surjective
#print axioms polynomial_limit
end Prism
end Taylor
end HigherReconstruction.OddRoof
