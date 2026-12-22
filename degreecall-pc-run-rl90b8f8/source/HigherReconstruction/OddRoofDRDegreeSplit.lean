import HigherReconstruction.OddRoofDRIntegerGrade

/-! Split the concrete graded tensor into its finitely many total degrees.
The homogeneous submodules in the degree-preservation statements are
separated by honest projections, not just labelled generating sets. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
open Finset DiscChart TargetAction InvariantCut
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 145000

variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] {n : ℕ}

local notation "T" => Tensor (k:=k) G n
local notation "V" => DirectSum ℤ (fun _ => T)
local notation "ι" => DirectSum.lof k ℤ (fun _ => T)
local notation "π" => DirectSum.component k ℤ (fun _ => T)

def embedDegree (d : Fin n → ℤ) : (⨂[k] i, G (d i)) →ₗ[k] V :=
  (ι (∑ i, d i)).comp (PiTensorProduct.map (fun i => letter (k:=k) G (d i)))

def degreeSplit : T →ₗ[k] V :=
  PiTensorProduct.lift (Mixed.glue (fun d =>
    (embedDegree (k:=k) G d).compMultilinearMap (PiTensorProduct.tprod k)))

theorem degreeSplit_pure (d : Fin n → ℤ) (x : ∀ i, G (d i)) :
    degreeSplit G (TargetAction.pure (k:=k) G d x) =
      ι (∑ i, d i) (TargetAction.pure G d x) := by
  rw [degreeSplit,TargetAction.pure,PiTensorProduct.lift.tprod]
  have h := Mixed.glue_at (k:=k) (B:=fun _ : Fin n => ℤ) (M:=fun _ d => G d)
    (Z:=V) (fun d => (embedDegree (k:=k) G d).compMultilinearMap
      (PiTensorProduct.tprod k)) d x
  refine h.trans ?_
  change embedDegree (k:=k) G d (PiTensorProduct.tprod k x) =
    ι (∑ i, d i) (TargetAction.pure G d x)
  rw [embedDegree,LinearMap.comp_apply,PiTensorProduct.map_tprod,TargetAction.pure]

def collectDegrees : V →ₗ[k] T :=
  DirectSum.toModule k ℤ T (fun _ => LinearMap.id)

theorem collect_split :
    (collectDegrees (k:=k) (n:=n) G).comp (degreeSplit G) = LinearMap.id := by
  apply tensor_ext G
  intro d x
  rw [LinearMap.comp_apply,degreeSplit_pure,collectDegrees,DirectSum.toModule_lof]

theorem degreeSplit_mem (p : ℤ) (x : T) :
    degreeSplit G x p ∈ componentSpace G n p := by
  let S := componentSpace (k:=k) G n p
  have h : S.mkQ.comp ((π p).comp (degreeSplit G)) = 0 := by
    apply tensor_ext G
    intro d y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,degreeSplit_pure,LinearMap.zero_apply]
    by_cases e : (∑ i, d i)=p
    · rw [e,DirectSum.component.lof_self,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨d,e,y,rfl⟩
    · rw [DirectSum.component.of,dif_neg e,map_zero]
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h x)

theorem degreeSplit_homogeneous {p : ℤ} (x : T) :
    x ∈ componentSpace G n p ↔ degreeSplit G x = ι p x := by
  constructor
  · intro hx
    unfold componentSpace at hx
    refine LinearMap.eqOn_span (f:=degreeSplit (k:=k) (n:=n) G) (g:=ι p) ?_ hx
    rintro y ⟨d,hd,u,rfl⟩
    rw [degreeSplit_pure,hd]
  · intro hx
    have h : π p (degreeSplit G x) ∈ componentSpace G n p := degreeSplit_mem G p x
    rwa [hx,DirectSum.component.lof_self] at h

#print axioms degreeSplit_pure
#print axioms collect_split
#print axioms degreeSplit_mem
#print axioms degreeSplit_homogeneous
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
