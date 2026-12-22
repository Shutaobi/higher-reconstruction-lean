import HigherReconstruction.OddRoofEvalSeries

/-! Recover the actual endpoint without a global nilpotence bound. This
is valid for an arbitrary linear output projection: in the application
only the length-one component of each operator needs to be summable. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Series
open Finset
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
set_option maxHeartbeats 800000

open HigherReconstruction.ContactFormal.BarLog
variable [CharZero k]

theorem final_value (N G T : Module.End k V) (nil : LocallyNilpotent N) (eq : 1+N = G)
    (A : ℕ → Module.End k V) (π Z : V →ₗ[k] W)
    (step : ∀ n, slope k A n =
      logarithm N nil * A n - A n * logarithm N nil)
    (hs : ∀ v, Sums (fun n => π (A n v)) (Z v))
    (chain : G.comp (A 0) = T.comp G) : Z = π.comp T := by
  let L := logarithm N nil
  have h (v : V) : Sums (fun n => ex k L n v) (G v) := by
    rw [← eq]
    exact expLog N nil v
  have hl := logarithm_is_locally_nilpotent N nil
  have compute (v : V) (n : ℕ) :
      ∑ i ∈ range (n+1), (π.comp (A i)) (ex k L (n-i) v) = π (ex k L n (A 0 v)) := by
    have t := congrArg (fun F : Module.End k V => π (F v)) (intertwine k step n)
    simp only [star,LinearMap.sum_apply,Module.End.mul_apply,map_sum] at t
    exact t
  have surj : Function.Surjective G := eq ▸ unipotent_surjective N nil
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := surj x
  have t := evaluate (fun i => π.comp (A i)) (fun n => ex k L n v) Z (G v)
    hs (exp_finite L hl v) (h v)
  simp only [compute] at t
  have u := determined t (move π (h (A 0 v)))
  have e := LinearMap.congr_fun chain v
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at e
  rw [u,e,LinearMap.comp_apply]

#print axioms final_value
end HigherReconstruction.OddRoof.Taylor.Series
