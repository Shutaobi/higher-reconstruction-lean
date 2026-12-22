
import HigherReconstruction.MoserCyclicPick
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 220000
variable {k X : Type u} [Field k] (w : X → ℕ)

def rep (x : ∀ n, Neck (k:=k) w n) : Words (k:=k) w :=
  ⟨fun n => (pick w n (x n)).val,fun n => (pick w n (x n)).property⟩

@[simp] theorem rep_read (x : ∀ n, Neck (k:=k) w n) : cyclicRead w (rep w x) = x :=
  funext fun n => pick_class w n (x n)

abbrev Quot (k : Type u) [Field k] (w : X → ℕ) := Words (k:=k) w ⧸ boundary (k:=k) w

def quotSlot (n : ℕ) : Quot k w →ₗ[k] Neck (k:=k) w n :=
  (boundary (k:=k) w).liftQ (R₂:=k) (M₂:=Neck (k:=k) w n) (τ₁₂:=RingHom.id k)
    ((neckProj w n).comp (slot w n)) (fun _ hx => LinearMap.mem_ker.mpr (congrFun hx n))

def quotRead : Quot k w →ₗ[k] (∀ n, Neck (k:=k) w n) :=
  LinearMap.pi (quotSlot (k:=k) w)

theorem quotRead_injective : Function.Injective (quotRead (k:=k) w) := by
  have H (z : Quot k w) (hz : quotRead w z = 0) : z = 0 := by
    obtain ⟨z,rfl⟩ := (boundary (k:=k) w).mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero (boundary (k:=k) w)).mpr (LinearMap.mem_ker.mpr hz)
  intro x y h
  have he : quotRead (k:=k) w (x-y) = 0 :=
    (map_sub (quotRead (k:=k) w) x y).trans ((congrArg (fun t => t - quotRead w y) h).trans (funext fun n => sub_self (quotRead w y n)))
  exact sub_eq_zero.mp (H (x-y) he)

theorem quotRead_surjective : Function.Surjective (quotRead (k:=k) w) := by
  intro x
  exact ⟨(boundary w).mkQ (rep w x),rep_read w x⟩

def quotientToPieces : Quot k w ≃ₗ[k] (∀ n, Neck (k:=k) w n) :=
  LinearEquiv.ofBijective (quotRead (k:=k) w) ⟨quotRead_injective w,quotRead_surjective w⟩

@[simp] theorem quotientToPieces_mk (x : Words (k:=k) w) :
    quotientToPieces w ((boundary w).mkQ x) = cyclicRead w x := rfl

def quotientTopology : TopologicalSpace (Words (k:=k) w ⧸ boundary (k:=k) w) :=
  TopologicalSpace.coinduced (boundary w).mkQ (wordsTopology w)

def piecesTopology : TopologicalSpace (∀ n, Neck (k:=k) w n) :=
  pointTopology (fun x n => x n)

theorem mkQ_quotient :
    @IsQuotientMap _ _ (wordsTopology (k:=k) w) (quotientTopology (k:=k) w) (boundary w).mkQ := by
  letI : TopologicalSpace (Words (k:=k) w) := wordsTopology w
  letI : TopologicalSpace (Words (k:=k) w ⧸ boundary (k:=k) w) := quotientTopology w
  exact ⟨(boundary w).mkQ_surjective,rfl⟩

theorem rep_continuous :
    @Continuous _ _ (piecesTopology (k:=k) w) (wordsTopology (k:=k) w) (rep w) :=
  point_factor _ _ _ fun n => ⟨n,fun x => (pick w n x).val,fun _ => rfl⟩

theorem read_continuous :
    @Continuous _ _ (wordsTopology (k:=k) w) (piecesTopology (k:=k) w) (cyclicRead w) := by
  apply point_factor
  intro n
  let g : Poly k X → Neck (k:=k) w n := fun p =>
    if h : p ∈ homogeneous k w n then neckProj w n ⟨p,h⟩ else 0
  refine ⟨n,g,?_⟩
  intro x
  change neckProj w n ⟨x.val n,x.property n⟩ = g (x.val n)
  dsimp only [g]
  rw [dif_pos (x.property n)]

def quotientPiecesHomeomorph :
    @Homeomorph (Words (k:=k) w ⧸ boundary (k:=k) w) (∀ n, Neck (k:=k) w n)
      (quotientTopology w) (piecesTopology w) := by
  letI : TopologicalSpace (Words (k:=k) w) := wordsTopology w
  letI : TopologicalSpace (Words (k:=k) w ⧸ boundary (k:=k) w) := quotientTopology w
  letI : TopologicalSpace (∀ n, Neck (k:=k) w n) := piecesTopology w
  refine ⟨(quotientToPieces w).toEquiv,?_,?_⟩
  · apply (mkQ_quotient (k:=k) w).continuous_iff.mpr
    exact read_continuous (k:=k) w
  · change Continuous ((quotientToPieces w).symm : (∀ n, Neck (k:=k) w n) → _)
    have h : ((quotientToPieces w).symm : (∀ n, Neck (k:=k) w n) → _) =
        (boundary w).mkQ ∘ rep w := by
      funext x
      apply (quotientToPieces w).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (rep_read w x).symm
    rw [h]
    exact (mkQ_quotient (k:=k) w).continuous.comp (rep_continuous w)

#print axioms quotientToPieces_mk
#print axioms quotientPiecesHomeomorph
end HigherReconstruction.Moser.CyclicComplete

