import HigherReconstruction.OddRoofGridExtend
/-! The original finite Laurent quadrature has the same estimate for the
σ-fixed target. The only change from the even estimate is the submodule
used to certify values; `step` and its signed keys are unchanged. -/

noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {R : Table P}

/-- The tail estimate before sampling the remaining source slots. -/
def FixedGuard31 (W : ℕ) (R : Table P) (r p : ℤ) : Prop :=
  ∀ js, Good W js → R js ∈ tail P .fixed (W:ℤ) (depth W js+r) (index js+p)

theorem fixedStepGuard31 (hW : 1 < W) (m : ℕ) (g : FixedGuard31 W R s q)
    (hx : x ∈ Weight.space k I W p r) :
    FixedGuard31 W (step hW m P (p,x) R) (r+s) ((p-1)+q) := by
  intro js hj
  apply Submodule.sum_mem
  intro j hm
  obtain ⟨e,hj',_⟩ := mem_keys.mp hm
  by_cases t : Weight.entry j x = 0
  · rw [t,zero_smul]
    exact Submodule.zero_mem _
  have l : r ≤ Weight.wt W j :=
    (Weight.fits (d:=p) (S:=fun i => r ≤ Weight.wt W i) ⟨x,hx⟩ j t).2
  have a := g (js++[j]) (good_append.mpr ⟨hj,by simpa [Good] using hj'⟩)
  rw [depth_snoc,index_snoc,e,add_assoc (index js)] at a
  exact Submodule.smul_mem _ _ (tail_mono P (by omega) a)

#print axioms fixedStepGuard31

end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
