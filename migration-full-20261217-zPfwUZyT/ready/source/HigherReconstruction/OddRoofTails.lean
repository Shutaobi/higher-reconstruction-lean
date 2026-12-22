import HigherReconstruction.OddRoofSlice

/-! The three concrete filtered complexes. all M,s : ℤ, so
we can also evaluate at each positive F^s required in DR 2.2. -/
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
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}

inductive Side where
  | even
  | odd
  | fixed
  deriving DecidableEq

def Side.parity : Side → Bool
  | .even => false
  | _ => true

def space : Side → ℤ → Submodule k (Arrays P)
  | .even => evenC P
  | .odd => oddC P
  | .fixed => plusC P

def tail (j : Side) (M s p : ℤ) : Submodule k (Arrays P) :=
  space P j p ⊓ lower k (functional P j.parity 0 (-M) 1) s

variable {M r : ℤ} {j : Side}

theorem tail_iff :
    f ∈ tail P j M s p ↔ f ∈ space P j p ∧ Taylor.Filtered P M s j.parity f :=
  and_congr Iff.rfl (threshold P)

theorem tail_mono (h : r ≤ s) : tail P j M s p ≤ tail P j M r p :=
  fun _ hf => ⟨hf.1,Lower.weaken hf.2 h⟩

theorem tail_grade (hf : f ∈ tail P j M s p) :
    ArrayGraded (wt j.parity P.g) p f := by
  cases j with
  | even | odd => exact hf.1.2
  | fixed => exact hf.1.1.2

theorem tail_norm (hf : f ∈ tail P j M s p) : norm (P.u,0) f := by
  cases j with
  | even | odd => exact hf.1.1
  | fixed => exact hf.1.1.1

theorem tail_avg (hf : f ∈ tail P .odd M s p) : avg f ∈ tail P .fixed M s p :=
  ⟨(reynolds P p ⟨f,hf.1⟩).property,bound_avg P (mode:=true) hf.2⟩

theorem tail_include : tail P .fixed M s p ≤ tail P .odd M s p := fun _ hf => ⟨hf.1.1,hf.2⟩

theorem weight_bracket {q : ℤ}
    (hf : Taylor.Filtered P M s mode f) (ht : Taylor.Filtered P M r mode t) :
    Taylor.Filtered P M (s+r) mode (bracket (wt mode P.g) p q f t) :=
  (threshold P).mp (((threshold P).mpr hf).brackets ((threshold P).mpr ht))

variable [CharZero k]

def raw : (j : Side) → RawDG k (wt j.parity P.g)
  | .even => dg₀ P
  | .odd => d P
  | .fixed => d P

abbrev dAt (j : Side) (p : ℤ) := δ (raw P j) p

theorem tail_d (hf : f ∈ tail P j M s p) : dAt P j p f ∈ tail P j M s (p+1) := by
  cases j with
  | even =>
    exact ⟨(even_unit P).stable hf.1,by
      simpa only [sub_zero] using bound_evenD P (s:=s) (c:=0) (i:=-M) (a:=1) (f:=f) hf.2 p⟩
  | odd =>
    exact ⟨odd_stable P hf.1,by
      simpa only [sub_zero] using bound_oddD P (s:=s) (c:=0) (i:=-M) (a:=1) (f:=f) hf.2 p⟩
  | fixed =>
    exact ⟨plus_stable P hf.1,by
      simpa only [sub_zero] using bound_oddD P (s:=s) (c:=0) (i:=-M) (a:=1) (f:=f) hf.2 p⟩

theorem tail_square (hf : f ∈ tail P j M s p) : dAt P j (p+1) (dAt P j p f) = 0 :=
  δ_square (raw P j) (tail_grade P hf)

def subD (j : Side) (M s p : ℤ) : tail P j M s p →ₗ[k] tail P j M s (p+1) :=
  (dAt P j p).restrict (fun _ => tail_d P)

theorem subD_square (j : Side) (M s p : ℤ) :
    (subD P j M s (p+1)).comp (subD P j M s p) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact tail_square P x.property

theorem tail_K (hf : f ∈ tail P .odd M s p) : K P f ∈ tail P .odd M s (p-1) :=
  ⟨K_mem P hf.1,by
    simpa only [add_zero] using bound_K P (s:=s) (c:=0) (i:=-M) (a:=1) (f:=f) hf.2⟩

theorem tail_literal (hf : f ∈ tail P .fixed M s p) : restrict P f ∈ tail P .even M s p :=
  ⟨rest_mem P hf.1.1,bound_restrict P (s:=s) (c:=0) (i:=-M) (a:=1) hf.2⟩

theorem tail_back (hf : f ∈ tail P .even M s p) : back P p f ∈ tail P .fixed M s p :=
  ⟨back_mem P hf.1,bound_back P (s:=s) (c:=0) (i:=-M) (a:=1) hf.2 p⟩

theorem tail_fixedH (hf : f ∈ tail P .fixed M s p) :
    fixedH P p f ∈ tail P .fixed M s (p-1) :=
  ⟨fixedH_mem P hf.1,by
    simpa only [add_zero] using bound_fixedH P (s:=s) (c:=0) (i:=-M) (a:=1) (f:=f) hf.2 p⟩

theorem tail_totalH (hf : f ∈ tail P .odd M s p) :
    totalH P p f ∈ tail P .odd M s (p-1) :=
  ⟨totalH_mem P hf.1,by
    simpa only [add_zero] using bound_totalH P (s:=s) (c:=0) (i:=-M) (a:=1) (f:=f) hf.2 p⟩

#print axioms tail_iff
#print axioms weight_bracket
#print axioms tail_d
#print axioms subD_square
#print axioms tail_K
#print axioms tail_literal
#print axioms tail_back
#print axioms tail_fixedH
#print axioms tail_totalH
end Prism
end Taylor
end HigherReconstruction.OddRoof
