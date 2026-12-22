import HigherReconstruction.FDWeak

/-!
# Ambient weak regularity extends to every finite free module
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth

variable [Module.Free S F] [Module.Finite S F]

theorem by_dual (l : List S) (y : F)
    (h : ∀ f : F →ₗ[S] S, f y ∈ part l S) : y ∈ part l F := by
  obtain ⟨n,a,b,_,_,hab⟩ := Module.Finite.exists_comp_eq_id_of_projective S F
  have hx : a (b y) = y := LinearMap.congr_fun hab y
  suffices b y ∈ part l (Fin n → S) from hx ▸ maps _ a this
  rw [←Finset.univ_sum_single (b y)]
  apply Submodule.sum_mem
  intro j _
  exact maps l (LinearMap.single S (fun _ => S) j) (h ((LinearMap.proj j).comp b))

theorem free (l : List S) (h : Weak S l) : Weak F l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [Weak] at h ⊢
    refine ⟨ih h.1,fun y hy => by_dual l _ ?_⟩
    intro f
    apply h.2
    rw [←map_smul]
    exact maps l f hy

#print axioms by_dual
#print axioms free
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

