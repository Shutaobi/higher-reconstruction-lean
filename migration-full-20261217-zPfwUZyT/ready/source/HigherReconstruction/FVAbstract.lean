import HigherReconstruction.FTAction
import HigherReconstruction.FUStrict
import HigherReconstruction.D5GeoMomentLift

/-!
# The actual tensor target and series target agree when the formal tensor is finite and nonzero
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}


variable {S P B : Type u} [CommRing S] [CommRing P] [Algebra S P]
    [Ring B] [Algebra S B] [Algebra (Base K) B]
    {L : Ideal S} {J : Ideal P}
    {D : Diagram (Weyl.diskArc c) B}

theorem tensor_series (p : Presented D)
    (h : Jets.Recognizes L J (algebraMap S P))
    (time : ∀ r ∈ ideal K, algebraMap (Base K) B r ∈ scalar L B)
    [Nontrivial (P ⊗[S] B)] [IsAdicComplete J (P ⊗[S] B)] :
    ∃ Φ : (P ⊗[S] B) ≃+* Disk.Quot c,
      (∀ x : B, Φ (1 ⊗ₜ[S] x) = p.toSeries (ideal K) x) ∧
      Matched (ideal K) _ J _ 13 Φ := by
  letI := disk_complete c
  exact identify p (low_arc c) (tensor_dense h B) (tensor_strict h)
    (action_powers time) (by decide : 0 < 13)
    (affine_le_disk p (scalar_of_action time) (tensor_proper h))

theorem tensor_linear (p : Presented D)
    (h : Jets.Recognizes L J (algebraMap S P))
    (time : ∀ r ∈ ideal K, algebraMap (Base K) B r ∈ scalar L B)
    [Nontrivial (P ⊗[S] B)] [IsAdicComplete J (P ⊗[S] B)]
    [Algebra K (P ⊗[S] B)]
    (coins : ∀ a : K, algebraMap K (P ⊗[S] B) a =
      1 ⊗ₜ[S] algebraMap (Base K) B (PowerSeries.C a)) :
    ∃ Φ : (P ⊗[S] B) ≃ₐ[K] Disk.Quot c,
      (∀ x : B, Φ (1 ⊗ₜ[S] x) = p.toSeries (ideal K) x) ∧
      Matched (ideal K) _ J _ 13 Φ.toRingEquiv := by
  obtain ⟨Φ,hΦ,cont⟩ := tensor_series p h time
  have hc (a : K) : Φ (algebraMap K (P ⊗[S] B) a) = algebraMap K (Disk.Quot c) a := by
    rw [coins,hΦ,AlgHom.commutes]
    rfl
  exact ⟨AlgEquiv.ofRingEquiv (f:=Φ) hc,hΦ,cont⟩

#print axioms tensor_linear
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

