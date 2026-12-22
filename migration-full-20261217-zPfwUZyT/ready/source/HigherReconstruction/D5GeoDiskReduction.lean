import HigherReconstruction.D5GeoDiskProducts
import HigherReconstruction.D5GeoParityCorner
import HigherReconstruction.GEKernel
import HigherReconstruction.GFConjugate
import HigherReconstruction.GBSandwich
import HigherReconstruction.FYDisk

/-!
The geometric even comparison need not agree with the marked
specialization. Cohomology exactness gives its kernel; the finite
ordinary presentation then implies surjectivity and an adjustment
of the target labeling. The shift is re-chosen only afterwards.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open Transfer
variable {c : K} {P W W' : Type u} [Ring P] [Algebra K P]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {D : Diagram (0 : Weyl.Vec K) P} {X : Fold K (Quot c) W} {Y : Fold K P W'}
    {ρ : Fold.Special X Y}

def parameter (c : K) := algebraMap (Base K) (Quot c) Disk.t

theorem parameter_apply (a : Quot c) : parameter c*a = (PowerSeries.X : Base K) • a :=
  (Algebra.smul_def (PowerSeries.X : Base K) a).symm

theorem full_sum (p : Presented D) : ∑ i, D.E i = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using (show D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1
    from p.one)

theorem special_counts (p : Presented D) (h : MOV.Hilbert D) :
    Module.finrank K P = 60 ∧ Module.finrank K (MOV.row D 1)=14 ∧
    Module.finrank K (MOV.col D 1)=14 ∧ Module.finrank K (Fold.evenIdeal K (D.E 1))=49 := by
  letI := Length.finite p
  obtain ⟨a,b,g⟩ := MOV.special h (full_sum p)
  exact ⟨a,b,g,Deleted.forty_nine p a⟩

variable (p : Presented D) (d : ρ.Realizes (parameter c))

include p d

theorem even_adjust :
    ∃ α : P ≃ₐ[K] P, Function.Surjective (ρ.rebase α).f ∧
      (∀ i, (ρ.rebase α).f (Disk.vertex (Weyl.diskArc c) i) = D.E i) ∧
      (∀ a, (ρ.rebase α).f (Disk.standard (Weyl.diskArc c) a) = D.X a) := by
  have ker : ∀ a : Quot c, ρ.r (X.i a)=0 ↔ ∃ y, a=(Disk.t : Base K) • y := by
    intro a
    rw [ρ.square,map_eq_zero_iff _ Y.inj,d.ker_even]
    exact exists_congr fun y => by rw [parameter_apply,eq_comm]; rfl
  obtain ⟨f,hf,_,v,g,α,hα⟩ := disk_reduction_from_kernel (c:=c)
    p Y.i Y.inj (ρ.r.comp X.i) (fun a => ⟨ρ.f a,(ρ.square a).symm⟩) ker
  have e : (ρ.rebase α).f = f := by
    ext a
    change α.symm (ρ.f a) = f a
    rw [AlgEquiv.symm_apply_eq]
    apply Y.inj
    rw [← ρ.square]
    exact hα a
  exact ⟨α,e.symm ▸ hf,by rw [e]; exact v,by rw [e]; exact g⟩

theorem even_onto : Function.Surjective ρ.f := by
  obtain ⟨α,h,_,_⟩ := even_adjust p d
  intro x
  obtain ⟨a,ha⟩ := h (α.symm x)
  exact ⟨a,α.symm.injective ha⟩

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
