import HigherReconstruction.NBExact

/-!
# Every localized summand of a finite power of G is projective wherever G is free
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {T X G : Type u} [CommRing T] [AddCommGroup X] [Module T X]
  [AddCommGroup G] [Module T G] (S : Submonoid T)
  [Module.Free (Localization S) (LocalizedModule S G)]

theorem projective_retract {n : ℕ} (i : X →ₗ[T] (Fin n → G)) (p : (Fin n → G) →ₗ[T] X)
    (e : p.comp i = LinearMap.id) : Module.Projective (Localization S) (LocalizedModule S X) := by
  let f (j : Fin n) : X →ₗ[T] G := (LinearMap.proj j).comp i
  let g (j : Fin n) : G →ₗ[T] X := p.comp (LinearMap.single T (fun _ => G) j)
  let I : LocalizedModule S X →ₗ[Localization S] (Fin n → LocalizedModule S G) :=
    LinearMap.pi fun j => LocalizedModule.map S (f j)
  let P : (Fin n → LocalizedModule S G) →ₗ[Localization S] LocalizedModule S X :=
    ∑ j, (LocalizedModule.map S (g j)).comp (LinearMap.proj j)
  apply Module.Projective.of_split I P
  apply LinearMap.ext
  apply localized_frame S (Localization S) (LocalizedModule.mkLinearMap S X)
  intro x
  change P (I (LocalizedModule.mk x 1)) = _
  dsimp only [P]
  rw [LinearMap.sum_apply]
  calc
    _ = (LocalizedModule.mkLinearMap S X) (p (∑ j, Pi.single j (i x j))) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change LocalizedModule.map S (g j) ((LocalizedModule.map S (f j)) (.mk x 1)) = _
      rw [LocalizedModule.map_mk,LocalizedModule.map_mk]
      rfl
    _ = _ := by rw [Finset.univ_sum_single,show p (i x) = x from LinearMap.congr_fun e x]

variable (C : Corner T G)

theorem localized_projective (X : Type u) [AddCommGroup X] [Module T X]
    [Module (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ X]
    [Module.Finite T X] [Module.Projective (Module.End T G)ᵐᵒᵖ X] :
    Module.Projective (Localization S) (LocalizedModule S (C.cutE X)) := by
  obtain ⟨n,i,p,e⟩ := C.proj_retract (X:=X)
  exact projective_retract S i p e

#print axioms projective_retract
#print axioms localized_projective
end HigherReconstruction.FiniteQuotient.Recognition
