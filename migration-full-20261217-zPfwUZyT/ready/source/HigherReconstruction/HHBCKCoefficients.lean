import HigherReconstruction.HHBCKStage
import HigherReconstruction.HHBCKAbove
import HigherReconstruction.HHPrimitiveHigh
import HigherReconstruction.HHPrimitiveMultiplicity
import HigherReconstruction.HHBlockField

/-! The coefficient vanishing lemma of §4 itself, with the hypotheses
stated on simple modules in the literal localization. Only left
finiteness is required, and the central actions need not coincide. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HHBarMap HHArityCone BarTriangular BarCoderivation BarDesuspension
universe u
variable {k R A Q J Z X : Type u} [Field k] [Ring R] [Algebra k R]
    [Ring Q] [Algebra k Q] {M : Model k A R} {N : Model k J R} {P : DGSide N Q}
    [AddCommGroup X] [Module k X] [Module (Env k R) X] [IsScalarTower k (Env k R) X]
    (t : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
    [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
    [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (finite : letI := leftModule k R X; Module.Finite R X)
    (roots : Block.RootCondition k) {cutoff : ℤ}
    (bound : Intrinsic.LocalizedAbove P cutoff)

include hm qi residue finite roots bound

theorem localized_primitive (p : ℤ) (hp : cutoff < p+1) :
    Vanishes M (actions k R X) p := by
  intro z hz
  obtain ⟨a,tower,comm,fin,_⟩ := central_data k R Z X finite
  let I := IsLocalRing.maximalIdeal Z
  letI := finite_residue k Z I residue
  have hI : I ≤ Ideal.jacobson ⊥ := IsLocalRing.maximalIdeal_le_jacobson ⊥
  exact bar_primitive M I hI (localized_comparison P (Block.eigen roots) t hm qi p)
    (fun i => bound i.1.carrier i.2.carrier _ hp) z hz

theorem localized_coefficients (p : ℤ) (hp : cutoff < p) :
    Subsingleton (HH M (actions k R X) p) :=
  vanishes_iff.mp (localized_primitive t hm qi residue finite roots bound (p-1) (by omega))

#print axioms localized_primitive
#print axioms localized_coefficients
end HigherReconstruction.HHPrimitive
end
