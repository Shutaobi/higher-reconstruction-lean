import HigherReconstruction.JJFree
import HigherReconstruction.JJLift
import HigherReconstruction.JJCharacter
import HigherReconstruction.GZEndMarking

/-!
# §7.4 the literal two vertices on the original endomorphism algebra
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

/-- The original nonfree summand is retained unchanged. -/
def oneBlock (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    M ≃ₗ[R] (Unit → M) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := by funext i; cases i;rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open FiniteQuotient.Recognition
local notation "a₀" => oneBlock R M
local notation "e₀" => endMark (N:=fun _ : Unit => M) a₀
variable {k : Type} [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]
  (nf : IsEmpty (Corner R M)) (hres : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (p : Character k ((C R M).A k))

omit [IsLocalRing R] in
theorem mark_one : e₀ (some ()) = 1 - (C R M).e := by
  have h := endMark_total (N:=fun _ : Unit => M) a₀
  rw [Fintype.sum_option,Fintype.sum_unique] at h
  exact eq_sub_of_add_eq' h

def component : Option Unit → (Λ →ₐ[k] k)
  | none => free (k:=k) nf hres
  | some _ => p.χ.comp ((C R M).read k)

def pair : Λ →ₐ[k] (Option Unit → k) :=
  Pi.algHom k (fun _ : Option Unit => k) (component nf hres p)

theorem free_read : pair nf hres p ((C R M).e) = Pi.single none 1 := by
  funext i
  cases i with
  | none =>
    rw [Pi.single_eq_same]
    exact map_one (point (k:=k) (R:=R) hres)
  | some j =>
    rw [Pi.single_eq_of_ne (show some j ≠ (none : Option Unit) by simp)]
    change p.χ ((C R M).read k ((C R M).e)) = 0
    rw [((C R M).laws k).kills,map_zero]

theorem pair_mark (i : Option Unit) : pair nf hres p (e₀ i) = Pi.single i 1 := by
  cases i with
  | none => exact free_read nf hres p
  | some j =>
    cases j
    rw [mark_one,map_sub,map_one,free_read]
    funext y;cases y <;> simp

theorem pair_onto : Function.Surjective (pair nf hres p) := by
  intro v
  refine ⟨v none • e₀ none + v (some ()) • e₀ (some ()),?_⟩
  rw [map_add,map_smul,map_smul,pair_mark,pair_mark]
  funext i;cases i <;> simp

theorem pair_detect [IsNoetherianRing R] [Module.Finite R M] (x : Λ)
    (h : ∀ i, pair nf hres p x i ≠ 0) : IsUnit x :=
  lift_unit nf x ((free_unit (k:=k) nf hres x).mp (h none))
    ((p.units _).mpr (h (some ())))

#print axioms oneBlock
#print axioms mark_one
#print axioms pair_mark
#print axioms pair_onto
#print axioms pair_detect
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

