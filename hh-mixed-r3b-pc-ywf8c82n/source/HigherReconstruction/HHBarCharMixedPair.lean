import HigherReconstruction.HHBarCharMixedTable
import HigherReconstruction.DiagonalCrossPair

/-!
The mixed cocycle equation specializes by coefficient detection. Its
p = -1 specialization is an ordinary k-linear two-object HH^0 cocycle
with precisely the existing two fiber cycles, not just the same classes.
The converse recovers every legal mixed path of an original System.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
namespace MixedSpecialization
open Prism Splice K.Polys
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
variable {D : RawDG k g} {W : Prism.Odd D} [Infinite k]
set_option maxHeartbeats 900000

theorem section_eq {f h : k → L k A}
    (e : ∀ r, ∃ x, Known r f x ∧ Known r h x) : f = h := by
  obtain ⟨_,hf,hh⟩ := e 0
  obtain ⟨P,hP⟩ := hf.poly
  obtain ⟨Q,hQ⟩ := hh.poly
  have eq : P = Q := by
    change (P : ℕ →₀ L k A) = (Q : ℕ →₀ L k A)
    apply Finsupp.ext
    intro r
    obtain ⟨_,a,b⟩ := e r
    rw [← extract_section P r,← extract_section Q r,hP,hQ,a.coeff,b.coeff]
  exact hP.symm.trans ((congrArg (sections k _) eq).trans hQ)

variable (z : Prism.Relative W p)

theorem front_coeff (r : ℕ) (w : Prism.Path k A) :
    Known r (fun t => Prism.front D p (paths z t) w) (Prism.front D p (z.co r) w) := by
  cases w with
  | nil => exact Known.zero
  | cons x w =>
    rcases x with ⟨a,j⟩
    exact (test z r j w).map (D.mul (θ g (p+1) a))

theorem back_coeff (r : ℕ) (i : Bool) (w : Prism.Path k A) :
    Known r (fun t => Prism.back D (paths z t) i w) (Prism.back D (z.co r) i w) := by
  cases w with
  | nil => exact Known.zero
  | cons x w =>
    exact ((test z r i (x::w).dropLast).map (θ g 1)).map
      (D.mul.flip ((x::w).getLast (by simp)).1)

theorem interior_coeff (r : ℕ) (s i : Bool) (w : Prism.Path k A) :
    Known r (fun t => inside W s i (ev (paths z t) i) w) (inside W s i (ev (z.co r) i) w) :=
  inside_coeff W s i w (fun t => ev (paths z t) i) (ev (z.co r) i) (test z r i)

theorem perturbation_coeff (r : ℕ) (i : Bool) (w : Prism.Path k A) :
    Known r (fun t => shifted W p (paths z t) i w) (shifted W p (z.co r) i w) :=
  ((test z r i w).shear W i (stop i w)).sub ((interior_coeff z r true i w).smul _)

theorem scalar (t : k) (i : Bool) (w : Prism.Path k A) :
    D.d (ev (paths z t) i w) =
      koszulSign k (p+1) • inside W false i (ev (paths z t) i) w +
      koszulSign k (p+1) • Prism.front D p (paths z t) w - Prism.back D (paths z t) i w -
      t • shifted W p (paths z t) i w := by
  have e : (fun s => D.d (ev (paths z s) i w)) =
      (fun s => koszulSign k (p+1) • inside W false i (ev (paths z s) i) w +
        koszulSign k (p+1) • Prism.front D p (paths z s) w - Prism.back D (paths z s) i w -
        s • shifted W p (paths z s) i w) := by
    apply section_eq
    intro r
    refine ⟨_,(test z r i w).map D.d,?_⟩
    rw [z.cocycle i w r]
    have h := (((interior_coeff z r false i w).smul (koszulSign k (p+1))).add
      ((front_coeff z r w).smul (koszulSign k (p+1)))).sub (back_coeff z r i w)
    have j : Known r (fun s => s • shifted W p (paths z s) i w)
        (previous (fun n => shifted W p (z.co n) i w) r) := by
      refine ⟨(perturbation_coeff z r i w).poly.X,?_⟩
      rw [extract_X (perturbation_coeff z r i w).poly]
      cases r with
      | zero => rfl
      | succ n => exact (perturbation_coeff z n i w).coeff
    exact h.sub j
  exact congrFun e t

def system : Splice.System W p where
  f := paths z
  poly := fun i js v => ⟨table z i js v,rfl⟩
  grade t i js _ _ hv := paths_grade z t i js hv
  scalar := scalar z

theorem recover_paths (F : Splice.System W p) (t : k) (i : Bool) (w : Prism.Path k A) :
    ev (paths F.relative t) i w = ev (F.f t) i w := by
  have e : (fun s => ev (paths F.relative s) i w) = (fun s => ev (F.f s) i w) :=
    section_eq fun r => ⟨_,test F.relative r i w,F.test r i w⟩
  exact congrFun e t

def pair (x : Prism.Relative W (-1)) (t : k) : Crossing.Two.Cocycle W t where
  paths := paths x t
  grade i js _ _ hv := paths_grade x t i js hv
  scalar := scalar x t

theorem pair_at (x : Prism.Relative W (-1)) (t : k) (i : Bool) :
    (pair x t).atObj i = fiber x i t := by
  apply Splice.symbol_inj
  rw [Crossing.Two.Cocycle.at_symbol]
  apply ext_word
  intro w
  have hw := mono_valid k i w
  have e : (fun s => ev (paths x s) i (monochrome k i w)) =
      (fun s => symbol ((restrictZ x i).specialize s) (word w)) := by
    apply section_eq
    intro r
    refine ⟨_,test x r i (monochrome k i w),poly_symbol (restrictZ x i) (word w),?_⟩
    rw [source_coeff,x.agrees i r _ hw,mono_tensor]
    rfl
  have a := congrFun e t
  change ev (paths x t) i (monochrome k i w) =
    symbol ((restrictZ x i).specialize t) (word w) at a
  rw [restrict_ev _ i _ hw,mono_tensor,restrictZ_specialize] at a
  exact a

#print axioms scalar
#print axioms recover_paths
#print axioms pair_at
end MixedSpecialization
end HigherReconstruction.Characteristic.DiagonalBar
end
