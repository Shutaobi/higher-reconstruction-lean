import HigherReconstruction.PCBarOuterComparison
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.Outer
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R N M L : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [AddCommGroup L] [Module k L] [Module R L] [IsScalarTower k R L]
    (I : Ideal R) (f : M →ₗ[R] M) (g : L →ₗ[R] L) (p : N →ₗ[R] M →ₗ[R] L)

theorem pair_natural (hp : ∀ x y, p x (f y) = g (p x y)) (n : ℕ)
    (x : Left k R N I 0 n ⊗[k] ModuleQuot R M I n) :
    Pairing.reduced k I p n (stageTwo (N:=N) I f 0 n x) =
      stageMap (k:=k) I g n (Pairing.reduced k I p n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    obtain ⟨a,rfl⟩ := moduleMk_surj k R N I n x
    obtain ⟨b,rfl⟩ := moduleMk_surj k R M I n y
    change Pairing.reduced k I p n
      (moduleMk k R N I n a ⊗ₜ[k] stageMap (k:=k) I f n (moduleMk k R M I n b)) = _
    rw [stageMap_mk,Pairing.reduced_tmul,Pairing.reduced_tmul,stageMap_mk,hp]

theorem extended_natural [IsAdicComplete I L] (hp : ∀ x y, p x (f y) = g (p x y))
    (x : TwoK k R N M I 0) :
    Pairing.extended k I p (completed (N:=N) I f 0 x) = g (Pairing.extended k I p x) := by
  apply (completeAugmentation k R L I).injective
  apply Subtype.ext
  funext n
  change moduleMk k R L I n (Pairing.extended k I p (completed (N:=N) I f 0 x)) =
      moduleMk k R L I n (g (Pairing.extended k I p x))
  rw [Pairing.extended_jet,completed_jet,← stageMap_mk,Pairing.extended_jet]
  exact pair_natural I f g p hp n _

#print axioms pair_natural
#print axioms extended_natural
end HigherReconstruction.PCTensor.Bar.Outer

