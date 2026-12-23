import HigherReconstruction.PaperJoins.Sec081D5OriginalFreeSlice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Faithfulness of the literal restriction to the eight binary covariant slots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open scoped TensorProduct
universe u
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def slotUnit22 {S : Type*} [Zero S] [One S] (j : Slot) : W S :=
  fun l => if l=j then 1 else 0

private theorem matrix_zero_from_cleared_slots22 {S : Type*} [CommRing S] [IsDomain S]
    (F : Mat S) (d : Slot → S) (hn : ∀ j, d j ≠ 0)
    (hz : ∀ j, F (d j • slotUnit22 j) = 0) : F = 0 := by
  have hu (j) : F (slotUnit22 j) = 0 := by
    funext l
    have h := congrFun (hz j) l
    rw [F.map_smul] at h
    change d j * F (slotUnit22 j) l = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (hn j)
  apply LinearMap.ext
  intro x
  have split : x = x .free • slotUnit22 .free + x .long • slotUnit22 .long +
      x .n • slotUnit22 .n + x .nh • slotUnit22 .nh + x .s • slotUnit22 .s +
      x .sh • slotUnit22 .sh + x .pos • slotUnit22 .pos + x .neg • slotUnit22 .neg := by
    funext k; cases k <;> simp [slotUnit22, smul_eq_mul]
  calc
    F x = _ := congrArg (fun t => F t) split
    _ = 0 := by simp only [map_add, map_smul, hu, smul_zero, zero_add]

variable {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
local instance faithfulCartan22 : Algebra (Cartan K) K := (zeroCartan K).toAlgebra
variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)

/-- The very `restrictAlg` used in `originalCovariantPhi`. Use hX and hZ
from the previously chosen φ; neither hU, the six mask reads, nor global
generation/flatness of a geometric bundle is a hypothesis. -/
theorem originalPolynomialRestrictionFaithful22 [CharZero K] (a ii : K)
    (φ : K ⊗[Cartan K] Γ →+*
      CovEnd (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii))
    (hX : ∀ j w, ((φ ((1 : K) ⊗ₜ[Cartan K] T.X j)) w).val =
      arrow (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C ii) j w.val)
    (hZ : ∀ w, ((φ ((1 : K) ⊗ₜ[Cartan K] T.Z)) w).val =
      ZZ (MvPolynomial.X 0) (MvPolynomial.X 1) w.val) :
    Function.Injective (restrictAlg (binRot a) (binRef K) (MvPolynomial.C a)
      (MvPolynomial.C ii)) := by
  let u : Cover K := MvPolynomial.X 0
  let v : Cover K := MvPolynomial.X 1
  let z := freeIn22 (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii) 1
  let A := fun j => φ ((1 : K) ⊗ₜ[Cartan K] T.X j)
  let N := (φ ((1 : K) ⊗ₜ[Cartan K] T.Z)) z
  let L := A .u₁ N
  let N' := A .v₁ L
  let B := A .v₂ N
  let B' := A .v₂ N'
  let col : Slot → covModule (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii) :=
    fun | .free => z | .long => L | .n => N | .nh => N'
        | .s => B | .sh => B' | .pos => A .qplus B | .neg => A .qminus B
  let d : Slot → Cover K :=
    fun | .free => 1 | .long => 2*u*v | .n => 4*u^2*v | .nh => 4*u*v^2
        | .s => 4*u^3*v | .sh => 4*u*v^3
        | .pos => u^3-MvPolynomial.C ii*v^3 | .neg => u^3+MvPolynomial.C ii*v^3
  let cleared : Slot → W (Cover K) :=
    fun | .n => (2*u*v) • (col .n).val + (col .nh).val
        | .nh => (2*u*v) • (col .n).val - (col .nh).val
        | .s => (2*u*v) • (col .s).val + (col .sh).val
        | .sh => (2*u*v) • (col .s).val - (col .sh).val
        | j => (col j).val
  have physical (j : Slot) : cleared j = d j • slotUnit22 j := by
    cases j <;> funext k <;> cases k <;>
      simp (config := { decide := true }) [cleared, d, slotUnit22, col, B', B, N', L, N, A,
        hX, hZ, arrow, ZZ, z, freeIn22, u, v, smul_eq_mul] <;> ring
  have test (pt : Fin 2 → K) {x : Cover K} (hx : MvPolynomial.eval pt x ≠ 0) : x ≠ 0 := by
    intro ex
    exact hx (by rw [ex, map_zero])
  have hn (j : Slot) : d j ≠ 0 := by
    cases j
    · exact test (fun _ => 1) (by norm_num [d,u,v])
    · exact test (fun _ => 1) (by norm_num [d,u,v])
    · exact test (fun _ => 1) (by norm_num [d,u,v])
    · exact test (fun _ => 1) (by norm_num [d,u,v])
    · exact test (fun _ => 1) (by norm_num [d,u,v])
    · exact test (fun _ => 1) (by norm_num [d,u,v])
    · exact test (fun k : Fin 2 => if k=0 then 1 else 0) (by norm_num [d,u,v])
    · exact test (fun k : Fin 2 => if k=0 then 1 else 0) (by norm_num [d,u,v])
  intro P Q hPQ
  let F : Mat (Cover K) := P.val - Q.val
  have kill (w : covModule (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii)) :
      F w.val = 0 := by
    change P.val w.val - Q.val w.val = 0
    apply sub_eq_zero.mpr
    exact congrArg Subtype.val (DFunLike.congr_fun hPQ w)
  have hc (j : Slot) : F (cleared j) = 0 := by
    cases j <;> simp [cleared, map_add, map_sub, map_smul, kill]
  have zeroF : F = 0 := matrix_zero_from_cleared_slots22 F d hn
    (fun j => (congrArg (fun x => F x) (physical j).symm).trans (hc j))
  exact Subtype.ext (sub_eq_zero.mp zeroF)

#print axioms originalPolynomialRestrictionFaithful22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
