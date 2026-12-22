import HigherReconstruction.HHBCSourceLeibniz
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction DiscChart Grid.Sym
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {W m n : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
local notation "T" => S k I W 1
local notation "J" => SourceFixed k I W

def siteVia (o : Weight.Labels I) (b : ℕ) (e : 1+b=m) (i : Fin m) : T (m+1) →ₗ[k] T m :=
  (castT e).toLinearMap.comp ((adjacentSlot o ((finCongr e).symm i)).comp
    (castT (show m+1=2+b by omega)).toLinearMap)

theorem siteVia_eq (o : Weight.Labels I) (a b : ℕ) (e : 1+a=m) (f : 1+b=m) (i : Fin m) :
    siteVia (k:=k) (W:=W) o a e i = siteVia o b f i := by
  have h : a=b := by omega
  subst b
  rfl

theorem orderedSite_via (o : Weight.Labels I) (b : ℕ) (e : 1+b=m) (i : Fin m) :
    orderedSite (k:=k) (W:=W) o i = siteVia o b e i :=
  siteVia_eq o (m-1) b (by have := i.isLt; omega) e i

omit [Fintype I] in
theorem castT_cancel {a b : ℕ} (e : a=b) (x : T a) :
    castT e.symm (castT e x) = x := by
  subst b
  simp [castT,PiTensorProduct.reindex_refl]

theorem ordered_eq_fixed [CharZero k] (o : Weight.Labels I) (z : J (2+n)) (e : 1+n=m) :
    orderedBinary o m (castT (show 2+n=m+1 by omega) z.val) =
      castT e (Q₂fixed o n z).val := by
  rw [orderedBinary,LinearMap.smul_apply,LinearMap.sum_apply,fixed_adjacent,map_smul,map_sum]
  congr 1
  apply Fintype.sum_equiv (finCongr e).symm
  intro i
  rw [orderedSite_via o n e i]
  change castT e (adjacentSlot o ((finCongr e).symm i) (castT _ (castT _ z.val))) = _
  rw [castT_cancel]

#print axioms ordered_eq_fixed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
