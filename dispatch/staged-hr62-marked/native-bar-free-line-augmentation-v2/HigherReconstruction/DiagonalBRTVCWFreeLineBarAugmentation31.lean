import HigherReconstruction.DiagonalBRTVCWFreeLineBarAppend31
import HigherReconstruction.DiagonalBRTVCWOmegaArityZeroEquivariance31

/-! Complete the arity-zero end of the actual free-line bar contraction.
The retraction evaluates at 1 and then uses the actual twisted R-action
on the same Ω-stage. The ordinary map re-enters as the literal arity-zero
equivariant component. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31

open FreeLineContraction31 (freeLine)
open GenericRaw (RowAt pack)
open GenericTensorDescend (coface)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable {N : Coh R}

private theorem action_acts31 (N : Coh R) (t : ℕ) (r : R) (x : stage k N t) :
    letI : Module R (stage k N t) := (StalkStages.modules k N t).modR
    StalkStages.acts k N t r x = r • x := by
  cases t <;> rfl

theorem acts_product31 (N : Coh R) (t : ℕ) (r s : R) (x : stage k N t) :
    StalkStages.acts k N t (r*s) x =
      StalkStages.acts k N t r (StalkStages.acts k N t s x) := by
  letI : Module R (stage k N t) := (StalkStages.modules k N t).modR
  simpa only [action_acts31] using (mul_smul r s x)

private def freeRead31 : stage k (freeLine R) 0 →ₗ[k] R where
  toFun := fun x => x
  map_add' _ _ := rfl
  map_smul' a x := by
    change algebraMap k R a * (show R from x) = a • (show R from x)
    exact (Algebra.smul_def a _).symm

def barOrdinaryAtOne31 (t : ℕ) (g : RowAt k (freeLine R) N 0 t) : RowAt k (freeLine R) N 0 t :=
  ((StalkStages.acts k N t).flip (g (show stage k (freeLine R) 0 from (1 : R)))).comp (freeRead31 k R)

theorem barOrdinaryAtOne_closed31 (t : ℕ) (g : RowAt k (freeLine R) N 0 t) :
    coface k R (freeLine R) (N:=N) 0 t (barOrdinaryAtOne31 k R t g) = 0 := by
  apply (OmegaArityZero31.coface_zero_iff_acts31 k t _).2
  intro r x
  change StalkStages.acts k N t (r * (show R from x)) (g (show stage k (freeLine R) 0 from (1 : R))) =
    StalkStages.acts k N t r (StalkStages.acts k N t (show R from x) (g (show stage k (freeLine R) 0 from (1 : R))))
  exact acts_product31 k R N t r _ _

theorem barOrdinaryAtOne_fixes_closed31 (t : ℕ) (g : RowAt k (freeLine R) N 0 t)
    (h : coface k R (freeLine R) (N:=N) 0 t g = 0) : barOrdinaryAtOne31 k R t g = g := by
  apply LinearMap.ext
  intro x
  have hx : action k (freeLine R) (show R from x) (show stage k (freeLine R) 0 from (1 : R)) = x := by
    change (show R from x) * 1 = (show R from x)
    exact mul_one _
  have e := (OmegaArityZero31.coface_zero_iff_acts31 k t g).1 h (show R from x) (show stage k (freeLine R) 0 from (1 : R))
  rw [hx] at e
  exact e.symm

theorem barArityZero_contract31 (t : ℕ) (g : RowAt k (freeLine R) N 0 t) :
    rightContract31 k R 0 t (coface k R (freeLine R) (N:=N) 0 t g) =
      g - barOrdinaryAtOne31 k R t g := by
  apply LinearMap.ext
  intro x
  let empty : Fin 0 → R := Fin.elim0
  have hh := rightContract_pack31 k R 0 t (coface k R (freeLine R) (N:=N) 0 t g) empty x
  change rightContract31 k R 0 t (coface k R (freeLine R) (N:=N) 0 t g) x = _ at hh
  rw [GenericRaw.eps_zero, one_smul, OmegaArityZero31.coface_zero_evaluation31,
    Fin.snoc_zero] at hh
  have hx : action k (freeLine R) (show R from x) (show stage k (freeLine R) 0 from (1 : R)) = x := by
    change (show R from x) * 1 = (show R from x)
    exact mul_one _
  rw [hx] at hh
  change _ = g x - StalkStages.acts k N t (show R from x) (g (show stage k (freeLine R) 0 from (1 : R)))
  rw [hh, sub_eq_add_neg, add_comm]

#print axioms acts_product31
#print axioms barOrdinaryAtOne_closed31
#print axioms barOrdinaryAtOne_fixes_closed31
#print axioms barArityZero_contract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
