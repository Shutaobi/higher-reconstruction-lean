
import HigherReconstruction.MoserCyclicPick
import HigherReconstruction.MoserCyclicCutImage
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
variable {k X : Type u} [Field k]

def jetRead (n : ℕ) : JetVec k X n →ₗ[k] (∀ i : Fin n, Neck (k:=k) (order (X:=X)) i.val) :=
  LinearMap.pi fun i => (neckProj order i.val).comp
    (((LinearMap.proj i).comp (wordJetModule k X n).subtype).codRestrict
      (homogeneous k order i.val) (fun x => x.property i))

theorem jetRead_eq_zero (n : ℕ) (x : JetVec k X n) :
    jetRead n x = 0 ↔ x ∈ trueJetComms k X n := by
  rw [trueJetComms_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change (LinearMap.ker (tracePiece order i.val)).mkQ ⟨x.val i,x.property i⟩ = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

def finiteCyclicSlot (n : ℕ) (i : Fin n) : CyclicJet k X n →ₗ[k] Neck (k:=k) (order (X:=X)) i.val :=
  (trueJetComms k X n).liftQ (R₂:=k) (M₂:=Neck (k:=k) (order (X:=X)) i.val)
    (τ₁₂:=RingHom.id k) ((LinearMap.proj i).comp (jetRead n))
    (fun x hx => LinearMap.mem_ker.mpr (congrFun ((jetRead_eq_zero n x).mpr hx) i))

def finiteCyclicRead (n : ℕ) : CyclicJet k X n →ₗ[k] (∀ i : Fin n, Neck (k:=k) (order (X:=X)) i.val) :=
  LinearMap.pi (finiteCyclicSlot (k:=k) (X:=X) n)

theorem finiteCyclicRead_inj (n : ℕ) : Function.Injective (finiteCyclicRead (k:=k) (X:=X) n) := by
  have h (x : CyclicJet k X n) (hx : finiteCyclicRead n x = 0) : x = 0 := by
    obtain ⟨x,rfl⟩ := cyclicProj_surj x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((jetRead_eq_zero n x).mp hx)
  intro x y e
  apply sub_eq_zero.mp
  exact h (x-y) ((map_sub (finiteCyclicRead n) x y).trans
    ((congrArg (fun z => z - finiteCyclicRead n y) e).trans (funext fun i => sub_self (finiteCyclicRead n y i))))

theorem finiteCyclicRead_surj (n : ℕ) : Function.Surjective (finiteCyclicRead (k:=k) (X:=X) n) := by
  intro x
  let p : JetVec k X n := ⟨fun i => (pick order i.val (x i)).val,fun i => (pick order i.val (x i)).property⟩
  exact ⟨cyclicProj k X n p,funext fun i => pick_class order i.val (x i)⟩

def finiteCyclicEquiv (n : ℕ) :
    CyclicJet k X n ≃ₗ[k] (∀ i : Fin n, Neck (k:=k) (order (X:=X)) i.val) :=
  LinearEquiv.ofBijective (finiteCyclicRead n) ⟨finiteCyclicRead_inj n,finiteCyclicRead_surj n⟩

@[simp] theorem finiteCyclicEquiv_proj (n : ℕ) (P : Words (k:=k) (order (X:=X))) (i : Fin n) :
    finiteCyclicEquiv n (cyclicProj k X n (truncate n P)) i = cyclicRead order P i.val := rfl

#print axioms finiteCyclicEquiv
end HigherReconstruction.Moser.CyclicComplete

