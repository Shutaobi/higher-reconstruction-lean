import HigherReconstruction.PaperJoins.Sec081D5ActualRestrictAlgFaithfulEightOriginalSections
import Mathlib.Data.Matrix.Basic

/-! The old polynomial McKay code only asserts preservation of invariant
columns. We derive actual coefficient covariance under the two binary
symmetries on the whole eight-slot matrix. We never assume that a map
preserving an arbitrary invariant submodule must be equivariant. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open scoped TensorProduct
universe u
variable {K S : Type u} [Field K] [CommRing S] [Algebra K S]
set_option maxRecDepth 9500
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 250000

local instance originalSlotsFiniteCov81 : Fintype Slot where
  elems := {.free,.long,.n,.nh,.s,.sh,.pos,.neg}
  complete := by intro j; cases j <;> decide

def originalBinSlotUnit81 {S : Type u} [CommRing S] (l : Slot) : W S := fun j => if j=l then 1 else 0
def originalBinCoefficient81 (F : Mat S) (j l : Slot) : S := F (originalBinSlotUnit81 l) j

private theorem originalExpandEight81 (F : Mat S) (x : W S) (j : Slot) :
    F x j = ∑ l : Slot, originalBinCoefficient81 F j l * x l := by
  classical
  have exp : x = ∑ l : Slot, x l • originalBinSlotUnit81 l := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [originalBinSlotUnit81]
    · intro b _ h
      simp [originalBinSlotUnit81,Ne.symm h]
    · intro hn; exact (hn (Finset.mem_univ k)).elim
  calc
    F x j = F (∑ l : Slot, x l • originalBinSlotUnit81 l) j := congrArg (fun w => F w j) exp
    _ = ∑ l : Slot, originalBinCoefficient81 F j l * x l := by
      simp only [map_sum, map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

private def binaryCoefficientTransport81 (σ : S →ₐ[K] S) (F : Mat S) : Mat S :=
  LinearMap.pi (fun j => ∑ l : Slot, σ (originalBinCoefficient81 F j l) • LinearMap.proj l)

private theorem binaryTransportRead81 (σ : S →ₐ[K] S) (F : Mat S) (x : W S) (j : Slot) :
    binaryCoefficientTransport81 σ F x j = ∑ l : Slot, σ (originalBinCoefficient81 F j l) * x l := by
  simp [binaryCoefficientTransport81, LinearMap.sum_apply,smul_eq_mul]

private theorem binaryTransportCoefficient81 (σ : S →ₐ[K] S) (F : Mat S) (j l : Slot) :
    originalBinCoefficient81 (binaryCoefficientTransport81 σ F) j l = σ (originalBinCoefficient81 F j l) := by
  classical
  unfold originalBinCoefficient81
  rw [binaryTransportRead81, Finset.sum_eq_single l]
  · simp [originalBinSlotUnit81,originalBinCoefficient81]
  · intro b _ h; simp [originalBinSlotUnit81,h]
  · intro hn; exact (hn (Finset.mem_univ l)).elim

private def twistedSlots81 (r : Slot→S) (τ : Slot→Slot) : Mat S :=
  LinearMap.pi (fun j => r j • LinearMap.proj (τ j))

private theorem originalFullWidthFromFaithfulCovariantRead81
    (g h : S →ₐ[K] S) (a i : S) (faith : Function.Injective (restrictAlg g h a i))
    (A B : Mat S) (cmp : ∀ x : W S, Cov g h a i x → A x = B x) : A = B := by
  let D := A-B
  have hz (x : W S) (hx : Cov g h a i x) : D x = 0 := sub_eq_zero.mpr (cmp x hx)
  let q : keep g h a i := ⟨D, fun x hx => by rw [hz x hx]; exact (covModule g h a i).zero_mem⟩
  have zr : restrictAlg g h a i q = restrictAlg g h a i 0 := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact hz w.val w.property
  have dz : D = 0 := congrArg Subtype.val (faith zr)
  exact sub_eq_zero.mp dz

private theorem originalIntertwinerFromActualCovariants81
    (g h σ : S →ₐ[K] S) (a i : S) (faith : Function.Injective (restrictAlg g h a i))
    (F : keep g h a i) (r : Slot→S) (τ : Slot→Slot)
    (act : ∀ x : W S, Cov g h a i x → ∀ j, σ (x j) = r j * x (τ j)) :
    (twistedSlots81 r τ).comp F.val = (binaryCoefficientTransport81 σ F.val).comp (twistedSlots81 r τ) := by
  apply originalFullWidthFromFaithfulCovariantRead81 g h a i faith
  intro x hx
  funext j
  change r j * F.val x (τ j) = binaryCoefficientTransport81 σ F.val (twistedSlots81 r τ x) j
  rw [←act _ (F.property x hx) j,originalExpandEight81 F.val x j,binaryTransportRead81,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  change σ (originalBinCoefficient81 F.val j l * x l) = σ (originalBinCoefficient81 F.val j l) * (r l * x (τ l))
  rw [map_mul,act x hx l]

private theorem originalWeightCoefficientAt81
    (g h σ : S →ₐ[K] S) (a i : S) (faith : Function.Injective (restrictAlg g h a i))
    (F : keep g h a i) (r : Slot→S) (τ : Slot→Slot) (ht : Function.Involutive τ)
    (act : ∀ x : W S, Cov g h a i x → ∀ j, σ (x j) = r j * x (τ j)) (j l : Slot) :
    r j * originalBinCoefficient81 F.val (τ j) (τ l) = σ (originalBinCoefficient81 F.val j l) * r l := by
  classical
  have on (k : Slot) : twistedSlots81 r τ (originalBinSlotUnit81 (τ k)) = r k • originalBinSlotUnit81 k := by
    funext b
    change r b * (if τ b=τ k then 1 else 0) = r k * (if b=k then 1 else 0)
    by_cases hk : b=k
    · subst b; simp
    · have hk' : τ b ≠ τ k := fun h => hk (ht.injective h)
      simp [hk,hk']
  have cut := congrArg (fun p : Mat S => p (originalBinSlotUnit81 (τ l)) j)
    (originalIntertwinerFromActualCovariants81 g h σ a i faith F r τ act)
  change r j * originalBinCoefficient81 F.val (τ j) (τ l) =
    binaryCoefficientTransport81 σ F.val (twistedSlots81 r τ (originalBinSlotUnit81 (τ l))) j at cut
  rw [on, map_smul] at cut
  change _ = r l * originalBinCoefficient81 (binaryCoefficientTransport81 σ F.val) j l at cut
  exact cut.trans (by rw [binaryTransportCoefficient81, mul_comm])

variable {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ]
local instance selectedCartanCoefficient81 : Algebra (Cartan K) K := (zeroCartan K).toAlgebra

/-- Universal Kar data supplies the old polynomial φ on named arrows, then
the eight ORIGINAL cleared covariant columns. Only these establish full
intertwining of the tested preservation-of-covariants matrix. -/
theorem originalKarPolynomialKeepFullTwoCoefficientEquations81 [CharZero K]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (univ : Extending.Universal T) (a i : K) (ha : a^2=a-1) (hi : i^2 = -1)
    (F : keep (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C i)) (j l : Slot) :
    weight (MvPolynomial.C a) j * originalBinCoefficient81 F.val j l =
      binRot a (originalBinCoefficient81 F.val j l) * weight (MvPolynomial.C a) l ∧
    refWeight (MvPolynomial.C i) j * originalBinCoefficient81 F.val (twin j) (twin l) =
      binRef K (originalBinCoefficient81 F.val j l) * refWeight (MvPolynomial.C i) l := by
  letI : Algebra K (CovEnd (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C i)) :=
    invMatK (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C i)
  obtain ⟨φ,_,hX,_,hZ⟩ := polynomialCovariantPhi T univ a i ha hi
  have faith := originalPolynomialRestrictionFaithful22 T a i φ.toRingHom hX hZ
  constructor
  · exact originalWeightCoefficientAt81 _ _ (binRot a) _ _ faith F (weight (MvPolynomial.C a)) id
      (fun _ => rfl) (fun x hx idx => (hx idx).1) j l
  · exact originalWeightCoefficientAt81 _ _ (binRef K) _ _ faith F (refWeight (MvPolynomial.C i)) twin
      (by intro idx; cases idx <;> rfl) (fun x hx idx => (hx idx).2) j l

#print axioms originalKarPolynomialKeepFullTwoCoefficientEquations81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
