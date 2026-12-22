import HigherReconstruction.OddRoofGridRun
/-! Filteredness on atoms implies the full tail estimate for every
finite quadrature. Each nonzero summand uses an actual input
coefficient, so its depth is at least the asserted input depth. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}


def Guard (W : ℕ) (R : Table P) (r p : ℤ) : Prop :=
  ∀ js, Good W js → R js ∈ tail P .even (W:ℤ) (depth W js+r) (index js + p)

variable {R : Table P} (hW : 1 < W) (m : ℕ)

omit [Fintype I] in
theorem depth_snoc (W : ℕ) (js : List (Key I)) (j : Key I) :
    depth W (js++[j]) = depth W js + Weight.wt W j := by simp [depth]

omit [Fintype I] [DecidableEq I] in
theorem index_snoc (js : List (Key I)) (j : Key I) :
    index (js++[j]) = index js + (deg j-1) := by
  simp only [index,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  omega

omit [Fintype I] [DecidableEq I] in
theorem out_snoc (u : Word k I) (p : ℤ) (x : LP k I) :
    out (u++[(p,x)]) = out u + (p-1) := by
  simp [out,shift]
  omega

theorem step_guard (g : Guard W R s q) (hx : x ∈ Weight.space k I W p r) :
    Guard W (step hW m P (p,x) R) (r+s) ((p-1)+q) := by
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

theorem eval_guard (hu : Bound W r u) (g : Guard W R s q) :
    eval hW m R u ∈ tail P .even (W:ℤ) (r+s) (out u+q) := by
  induction hu generalizing R s q with
  | empty => exact g [] (by simp [Good])
  | @snoc a b p u x _ _ hx ih =>
    rw [eval_snoc,out_snoc,add_assoc,add_assoc]
    exact ih (step_guard hW m g hx)

structure Certified (W : ℕ) (R : Table P) : Prop where
  nil : R [] = 0
  estimate : ∀ js, Good W js → R js ∈ tail P .even (W:ℤ) (depth W js) (index js)

theorem Certified.guard (g : Certified W R) : Guard W R 0 0 := by
  intro js hj
  rw [add_zero,add_zero]
  exact g.estimate js hj

theorem estimate (g : Certified W R) (hu : Bound W r u) :
    eval hW m R u ∈ tail P .even (W:ℤ) r (out u) := by
  simpa only [add_zero] using eval_guard hW m hu g.guard

#print axioms depth_snoc
#print axioms index_snoc
#print axioms out_snoc
#print axioms step_guard
#print axioms eval_guard
#print axioms estimate
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
