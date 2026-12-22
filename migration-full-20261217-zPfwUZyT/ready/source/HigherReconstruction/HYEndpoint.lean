import HigherReconstruction.HYResidue
import HigherReconstruction.HXSplit
import HigherReconstruction.HUBase
import HigherReconstruction.D5GeoFinite
import HigherReconstruction.D5GeoFoldCentre

/-!
# Split A₁ at the genuine generic singular prime, with no extension of Frac(K[[t]])
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Height.Prime FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000



open Chart GenericDoubleRoot Singular Section V
open MvPowerSeries (X C)
variable {K : Type u} [Field K] [CharZero K] (c : K)
attribute [local instance] p_prime

attribute [local instance] η_prime local_stalk

attribute [local instance] laurent

/-- Split over the ordinary Laurent field, not just its algebraic closure. -/
theorem actual_A₁ (b : K) (hb : b^2 = -360) :
    Nonempty (completion c ≃ₐ[Generic K] completeAt (A₁ : Ring3 (Generic K))) := by
  obtain ⟨e⟩ := split c b hb (idG K)
  exact ⟨(marked c).trans e⟩

theorem unique_geometric {L : Type*} [Field L] (σ : Generic K →+* L) (x y z : L) :
    critical σ c x y z ↔
    x = 0 ∧ y = σ (ι K (singSection c (X V.y))) ∧ z = σ (ι K (singSection c (X V.z))) := by
  rw [geometric_critical,singSection_X,singSection_X]
  have h : ι K (sectionVars c V.z) = z₀ (idG K) c := shift_z c
  rw [h,z₀,idG,RingHom.id_apply,RingHom.id_apply,map_div₀,map_neg]
  rfl

/-- Conditions on the actual base used by both the marked ordinary and dg routes.
Serre's criterion and BGM are the only imported geometric statements here. -/
theorem base_geometry (root : HHPrimitive.Block.RootCondition K)
    (serre : Height.Serre (S K)) (bgm : Surface.BGM K) :
    Local.BaseFacts c ∧
    (toQuot (relative c)).Finite ∧ (toQuot (absolute c)).Finite ∧
    Module.Finite K (S K ⧸ Section.fibre (relative c)) ∧
    (Section.fibre (relative c)).radical = Section.origin K ∧
    (relative c).radical = p c ∧
    Nonempty ((stalk c ⧸ maximalIdeal (stalk c)) ≃+* Generic K) ∧
    Nonempty (completion c ≃ₐ[Generic K] completeAt (A₁ : Ring3 (Generic K))) := by
  obtain ⟨b,hb⟩ := Odd.squares root (-360)
  exact ⟨Local.base_facts c root serre bgm,finite_relative c,finite_absolute c,
    finite_fibre c _ le_rfl,origin_support c _ le_rfl le_sup_left,(common_radical c).1,
    ⟨fibre c⟩,actual_A₁ c b hb⟩

#print axioms actual_A₁
#print axioms unique_geometric
#print axioms base_geometry

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

