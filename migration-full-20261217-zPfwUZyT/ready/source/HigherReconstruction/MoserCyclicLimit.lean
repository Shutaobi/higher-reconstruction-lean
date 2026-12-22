
import HigherReconstruction.MoserCyclicFinite
import HigherReconstruction.MoserCyclicProduct
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 220000
variable {k X : Type u} [Field k]

def cyclicDown {m n : ℕ} (h : m ≤ n) : CyclicJet k X n →ₗ[k] CyclicJet k X m :=
  (finiteCyclicEquiv m).symm.toLinearMap.comp
    (LinearMap.pi fun i : Fin m => (LinearMap.proj (⟨i.val,i.isLt.trans_le h⟩ : Fin n)).comp (finiteCyclicEquiv n).toLinearMap)

@[simp] theorem cyclicDown_read {m n : ℕ} (h : m ≤ n) (y : CyclicJet k X n) (i : Fin m) :
    finiteCyclicEquiv m (cyclicDown h y) i = finiteCyclicEquiv n y ⟨i.val,i.isLt.trans_le h⟩ := by
  change finiteCyclicEquiv m ((finiteCyclicEquiv m).symm (fun i : Fin m =>
    finiteCyclicEquiv n y ⟨i.val,i.isLt.trans_le h⟩)) i = _
  rw [LinearEquiv.apply_symm_apply]

theorem cyclicDown_proj {m n : ℕ} (h : m ≤ n) (P : JetVec k X n) :
    cyclicDown h (cyclicProj k X n P) = cyclicProj k X m (rest h P) := by
  apply (finiteCyclicEquiv m).injective
  funext i
  rw [cyclicDown_read]
  rfl

def CyclicTower (k X : Type u) [Field k] : Submodule k (∀ n, CyclicJet k X n) where
  carrier := {y | ∀ n, cyclicDown (Nat.le_succ n) (y (n+1)) = y n}
  zero_mem' n := map_zero _
  add_mem' hx hy n := by rw [Pi.add_apply,Pi.add_apply,map_add,hx n,hy n]
  smul_mem' a x hx n := by
    change cyclicDown (Nat.le_succ n) (a • x (n+1)) = a • x n
    rw [map_smul,hx n]

abbrev Limit := ↥(CyclicTower k X)

theorem lim_down (y : Limit (k:=k) (X:=X)) {m n : ℕ} (h : m ≤ n) :
    cyclicDown h (y.val n) = y.val m := by
  induction h with
  | refl =>
    apply (finiteCyclicEquiv m).injective
    funext i
    rw [cyclicDown_read]
  | @step n h ih =>
    have H := congrArg (cyclicDown h) (y.property n)
    rw [← ih,← H]
    apply (finiteCyclicEquiv m).injective
    funext i
    rw [cyclicDown_read,cyclicDown_read,cyclicDown_read]

def toLimit : (∀ n, Neck (k:=k) (order (X:=X)) n) →ₗ[k] Limit (k:=k) (X:=X) where
  toFun x := ⟨fun n => (finiteCyclicEquiv n).symm (fun i => x i.val),by
    intro n
    apply (finiteCyclicEquiv n).injective
    funext i
    rw [cyclicDown_read,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]⟩
  map_add' x y := by
    apply Subtype.ext; funext n
    change (finiteCyclicEquiv (k:=k) (X:=X) n).symm (fun i : Fin n => (x+y) i.val) =
      (finiteCyclicEquiv n).symm (fun i : Fin n => x i.val) + (finiteCyclicEquiv n).symm (fun i : Fin n => y i.val)
    exact map_add (finiteCyclicEquiv (k:=k) (X:=X) n).symm
      (fun i : Fin n => x i.val) (fun i : Fin n => y i.val)
  map_smul' c x := by
    apply Subtype.ext; funext n
    change (finiteCyclicEquiv (k:=k) (X:=X) n).symm (fun i : Fin n => (c • x) i.val) =
      c • (finiteCyclicEquiv n).symm (fun i : Fin n => x i.val)
    have h : (fun i : Fin n => (c • x) i.val) = c • (fun i : Fin n => x i.val) := funext fun _ => rfl
    exact (congrArg (finiteCyclicEquiv (k:=k) (X:=X) n).symm h).trans
      (map_smul (finiteCyclicEquiv (k:=k) (X:=X) n).symm c (fun i : Fin n => x i.val))

def fromLimit : Limit (k:=k) (X:=X) →ₗ[k] (∀ n, Neck (k:=k) (order (X:=X)) n) where
  toFun y n := finiteCyclicEquiv (n+1) (y.val (n+1)) ⟨n,Nat.lt_succ_self n⟩
  map_add' x y := by funext n; change finiteCyclicEquiv (n+1) (x.val (n+1) + y.val (n+1)) _ = _; rw [map_add]; rfl
  map_smul' c x := by funext n; change finiteCyclicEquiv (n+1) (c • x.val (n+1)) _ = _; rw [map_smul]; rfl

def piecesLimit :
    (∀ n, Neck (k:=k) (order (X:=X)) n) ≃ₗ[k] Limit (k:=k) (X:=X) where
  toLinearMap := toLimit
  invFun := fromLimit
  left_inv x := by
    funext n
    change finiteCyclicEquiv (n+1) ((finiteCyclicEquiv (n+1)).symm (fun i : Fin (n+1) => x i.val)) _ = _
    rw [LinearEquiv.apply_symm_apply]
  right_inv y := by
    apply Subtype.ext
    funext n
    apply (finiteCyclicEquiv n).injective
    funext i
    change finiteCyclicEquiv n ((finiteCyclicEquiv n).symm (fun j : Fin n =>
      finiteCyclicEquiv (j.val+1) (y.val (j.val+1)) ⟨j.val,Nat.lt_succ_self _⟩)) i =
      finiteCyclicEquiv n (y.val n) i
    rw [LinearEquiv.apply_symm_apply,← lim_down y (Nat.succ_le_of_lt i.isLt),cyclicDown_read]

def toCyclicLimit :
    (Words (k:=k) (order (X:=X)) ⧸ boundary (k:=k) order) ≃ₗ[k] Limit (k:=k) (X:=X) :=
  (quotientToPieces order).trans piecesLimit

theorem toCyclicLimit_mk (P : Words (k:=k) (order (X:=X))) (n : ℕ) :
    (toCyclicLimit ((boundary order).mkQ P)).val n = cyclicProj k X n (truncate n P) := by
  apply (finiteCyclicEquiv n).injective
  funext i
  change finiteCyclicEquiv n ((finiteCyclicEquiv n).symm (fun i : Fin n => cyclicRead order P i.val)) i = _
  rw [LinearEquiv.apply_symm_apply,finiteCyclicEquiv_proj]

#print axioms cyclicDown_proj
#print axioms toCyclicLimit_mk
end HigherReconstruction.Moser.CyclicComplete

