import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternal

/-! The genuine complex Ω_nc^t(B) as a complex of R-modules, with the
twisted R-module instances already constructed termwise. No finiteness
over R is asserted for positive stages. This is separate from the
bounded coherent object type. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedOmegaObject
open DiagonalTower (Cochain)
open BoundedOmegaDifferential (omegaD omegaD_acts omegaD_square stageMap_acts)
open BoundedSingularInternal (move omegaD_move)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- Original B degree underlying the Ω-degree j. -/
def base (j : ℤ) : ℕ → ℤ
  | 0 => j
  | t+1 => j + Int.ofNat (t+1)

private theorem base_succ (j : ℤ) (t : ℕ) : base j t + 1 = base (j+1) t := by
  cases t with
  | zero => rfl
  | succ t =>
    change j + Int.ofNat (t+1) + 1 = (j+1) + Int.ofNat (t+1)
    omega

abbrev Term (B : BoundedCoh R) (t : ℕ) (j : ℤ) := stage k (B.term (base j t)) t

local instance termModule (B : BoundedCoh R) (t : ℕ) (j : ℤ) : Module R (Term k B t j) :=
  (StalkStages.modules k (B.term (base j t)) t).modR

private theorem acts_is_smul (M : Coh R) (t : ℕ) (r : R) (x : stage k M t) :
    letI : Module R (stage k M t) := (StalkStages.modules k M t).modR
    StalkStages.acts k M t r x = r • x := by
  cases t with
  | zero => rfl
  | succ t => rfl

def rawD (B : BoundedCoh R) (t : ℕ) (j : ℤ) : Term k B t j →ₗ[k] Term k B t (j+1) :=
  (move k B t (base_succ j t)).comp (omegaD k B t (base j t))

theorem rawD_acts (B : BoundedCoh R) (t : ℕ) (j : ℤ) (r : R) (x : Term k B t j) :
    rawD k B t j (StalkStages.acts k (B.term (base j t)) t r x) =
      StalkStages.acts k (B.term (base (j+1) t)) t r (rawD k B t j x) := by
  change move k B t (base_succ j t) (omegaD k B t (base j t)
      (StalkStages.acts k (B.term (base j t)) t r x)) =
    StalkStages.acts k (B.term (base (j+1) t)) t r
      (move k B t (base_succ j t) (omegaD k B t (base j t) x))
  rw [omegaD_acts]
  exact LinearMap.congr_fun (stageMap_acts k (M:=B.term (base j t+1)) (N:=B.term (base (j+1) t))
    (BoundedCoh.castComponent B (base_succ j t)) t r) (omegaD k B t (base j t) x)

def differential (B : BoundedCoh R) (t : ℕ) (j : ℤ) : Term k B t j →ₗ[R] Term k B t (j+1) where
  toFun := rawD k B t j
  map_add' := (rawD k B t j).map_add
  map_smul' r x := by
    change rawD k B t j (r • x) = r • rawD k B t j x
    simpa only [acts_is_smul] using rawD_acts k B t j r x

theorem differential_square (B : BoundedCoh R) (t : ℕ) (j : ℤ) (x : Term k B t j) :
    differential k B t (j+1) (differential k B t j x) = 0 := by
  change rawD k B t (j+1) (rawD k B t j x) = 0
  simp only [rawD, LinearMap.comp_apply, omegaD_move, omegaD_square, map_zero]

def omegaComplex (B : BoundedCoh R) (t : ℕ) : Cochain.{u,u} R where
  X := Term k B t
  d := differential k B t
  dd := differential_square k B t

#print axioms rawD_acts
#print axioms differential_square
#print axioms omegaComplex
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedOmegaObject
end
