import HigherReconstruction.PCTopology
import HigherReconstruction.PCFiniteJets

/-!
# Linear product neighbourhoods are the product topology

The first tensor factor does NOT have the uniform I-adic topology on
the infinite product. Its neighbourhoods restrict only finitely many
coordinates, to a possibly large adic precision. Both continuities
under an arbitrary product-coordinate equivalence are verified.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarBirthLimit
open scoped Pointwise TensorProduct
universe u
variable {k R P A : Type u} [CommRing R] [AddCommGroup P] [Module R P]

theorem same_topology [CommRing k] [Module k P] (F : Basis R P) (G : Basis k P)
    (h : ∀ n x, x ∈ F.atLevel n ↔ x ∈ G.atLevel n) : F.topology = G.topology := by
  apply le_antisymm
  · intro s hs x hx
    obtain ⟨n,hn⟩ := hs x hx
    exact ⟨n,fun y hy => hn y ((h n _).mp hy)⟩
  · intro s hs x hx
    obtain ⟨n,hn⟩ := hs x hx
    exact ⟨n,fun y hy => hn y ((h n _).mpr hy)⟩

variable (I : Ideal R) (E : P ≃ₗ[R] (A → R)) (b : A → ℕ)

def productTopology (A : Type u) : TopologicalSpace (A → R) := by
  letI := (adicBasis I R).topology
  exact inferInstance

theorem power_eq (n : ℕ) : (adicBasis I R).atLevel n = I ^ n := by
  change (I ^ n • ⊤ : Submodule R R) = I ^ n
  simp

theorem forward_continuous :
    @Continuous P (A → R) (prodBasis I E b).topology (productTopology I A) E := by
  letI := (adicBasis I R).topology
  letI := (prodBasis I E b).topology
  apply continuous_pi
  intro a
  rw [continuous_def]
  intro s hs x hx
  obtain ⟨n,hn⟩ := hs (E x a) hx
  refine ⟨max n (b a),fun y hy => hn (E y a) ?_⟩
  have h := (visible_ker I E b _ _).mp hy ⟨a,le_max_right n (b a)⟩
  rw [power_eq]
  apply Ideal.pow_le_pow_right (le_max_left n (b a))
  rw [map_sub] at h
  exact h

theorem adic_ball_open (n : ℕ) (x : R) :
    @IsOpen R (adicBasis I R).topology {y | y - x ∈ (I ^ n : Ideal R)} := by
  intro y hy
  refine ⟨n,fun z hz => ?_⟩
  rw [power_eq] at hz
  change z - x ∈ (I ^ n : Ideal R)
  rw [← sub_add_sub_cancel z y x]
  exact (I ^ n : Ideal R).add_mem hz hy

theorem inverse_continuous [∀ n, Finite (Seen b n)] :
    @Continuous (A → R) P (productTopology I A) (prodBasis I E b).topology E.symm := by
  letI := (adicBasis I R).topology
  letI := (prodBasis I E b).topology
  rw [continuous_def]
  intro s hs
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨n,hn⟩ := hs (E.symm x) hx
  let B (c : Seen b n) : Set (A → R) := {y | y c.val - x c.val ∈ (I ^ n : Ideal R)}
  have hb (c : Seen b n) : IsOpen (B c) := by
    have he : Continuous (fun y : A → R => y c.val) := continuous_apply c.val
    exact (adic_ball_open I n (x c.val)).preimage he
  refine ⟨⋂ c, B c,?_,isOpen_iInter_of_finite hb,Set.mem_iInter.mpr (fun c => ?_)⟩
  · intro y hy
    apply hn
    apply (visible_ker I E b _ _).mpr
    intro c
    rw [map_sub,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact Set.mem_iInter.mp hy c
  · change x c.val - x c.val ∈ (I ^ n : Ideal R)
    rw [sub_self]
    exact Submodule.zero_mem _

#print axioms same_topology
#print axioms forward_continuous
#print axioms inverse_continuous
end HigherReconstruction.PCTensor

