import HigherReconstruction.D5GeoCoordinates

/-!
# Division by the transverse coordinates

Every formal series is a series in t plus a sum x f + y g + z h.
The coefficient proof does not pass from polynomial equalities to
infinite summations in a quotient.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Section
open Singular V
open MvPowerSeries (X C constantCoeff HasSubst substAlgHom)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

omit [CharZero K]
local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)

theorem axisSubst : HasSubst (fun _ : Unit => 𝕋) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => MvPowerSeries.constantCoeff_X _)

def axis : O K →ₐ[K] S K := substAlgHom axisSubst

@[simp] theorem axis_X : axis (PowerSeries.X : O K) = 𝕋 :=
  MvPowerSeries.substAlgHom_X axisSubst ()

@[simp] theorem axis_C (a : K) : axis (PowerSeries.C a) = C a :=
  AlgHom.commutes axis a

@[simp] theorem on_axis (c : K) (a : O K) : singSection c (axis a) = a :=
  Chart.composed_id axisSubst (section_canSubst c) (fun _ => singSection_X c t) a

theorem axis_coeff (a : O K) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single t n) (axis a) = PowerSeries.coeff n a := by
  rw [axis,MvPowerSeries.coe_substAlgHom,MvPowerSeries.coeff_subst axisSubst]
  rw [finsum_eq_single _ (Finsupp.single () n)]
  · rw [Finsupp.prod_single_index (h:= fun _ : Unit => fun e : ℕ => 𝕋 ^ e) (pow_zero _),MvPowerSeries.coeff_X_pow,if_pos rfl]
    change PowerSeries.coeff n a • (1:K) = _
    simp
  · intro d hd
    have de : d = Finsupp.single () (d ()) := by apply Finsupp.ext; intro u; cases u; simp
    have hn : Finsupp.single t n ≠ Finsupp.single t (d ()) := by
      intro h
      have h' := DFunLike.congr_fun h t
      simp only [Finsupp.single_eq_same] at h'
      exact hd (de.trans (congrArg (Finsupp.single ()) h'.symm))
    rw [de]
    rw [Finsupp.prod_single_index (h:= fun _ : Unit => fun e : ℕ => 𝕋 ^ e) (pow_zero _),MvPowerSeries.coeff_X_pow,if_neg hn,smul_zero]

def choose (d : Exp) : V := if d x ≠ 0 then x else if d y ≠ 0 then y else z

def tail (j : V) (f : S K) : S K :=
  fun d => if choose (Finsupp.single j 1 + d) = j then
    MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0

theorem tail_coeff (j : V) (f : S K) (d : Exp) :
    MvPowerSeries.coeff d (tail j f) = if choose (Finsupp.single j 1 + d) = j then
      MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0 := rfl

theorem recover_coeff (j : V) (f : S K) (d : Exp)
    (hz : ∀ n, MvPowerSeries.coeff (Finsupp.single t n) f = 0) :
    MvPowerSeries.coeff d (X j * tail j f) = if choose d = j then MvPowerSeries.coeff d f else 0 := by
  unfold MvPowerSeries.X
  rw [MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single j 1 ≤ d
  · rw [if_pos h, one_mul, tail_coeff, add_tsub_cancel_of_le h]
  · rw [if_neg h]
    split
    · next hj =>
        have hd : d (choose d) = 0 := by
          rw [hj]
          by_contra h₁
          exact h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h₁))
        have hx : d x = 0 := by by_contra hx; simp [choose,hx] at hd
        have hy : d y = 0 := by by_contra hy; simp [choose,hx,hy] at hd
        have hs : d z = 0 := by simpa [choose,hx,hy] using hd
        have hdt : d = Finsupp.single t (d t) := by
          ext i; cases i <;> simp [hx,hy,hs]
        rw [hdt,hz]
    · rfl

theorem division (f : S K) :
    ∃ (a : O K) (l m n : S K), f = axis a + 𝕏*l + 𝕐*m + ℤz*n := by
  let a : O K := PowerSeries.mk (fun n => MvPowerSeries.coeff (Finsupp.single t n) f)
  let g := f - axis a
  have hz : ∀ n, MvPowerSeries.coeff (Finsupp.single t n) g = 0 := by
    intro n
    simp only [g,map_sub,axis_coeff,a,PowerSeries.coeff_mk,sub_self]
  have he : g = 𝕏 * tail x g + 𝕐 * tail y g + ℤz * tail z g := by
    ext d
    simp only [map_add,recover_coeff _ _ _ hz]
    unfold choose
    split <;> simp
    split <;> simp
  refine ⟨a,tail x g,tail y g,tail z g,?_⟩
  rw [add_assoc (axis a) _ _,add_assoc,← he]
  simp [g]

end Section

end HigherReconstruction.D5Contact.Formal.Geometry
