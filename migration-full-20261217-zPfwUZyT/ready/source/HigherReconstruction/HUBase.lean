import HigherReconstruction.HTLocus
import HigherReconstruction.D5GeoGeneralSection
import HigherReconstruction.D5GeoNormal
import HigherReconstruction.HHBlockField

/-!
# Base facts on precisely R_c, before comparing its generic completion
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



open ResidueDual.Node.Sing Moment.Transfer GenericDoubleRoot
attribute [local instance] local_ring

/-- A choice of general plane means its t coefficient is nonzero.
The reduced line is identified by the actual quotient map. -/
def BaseFacts : Prop :=
  IsNoetherianRing (BaseRing c) ∧ IsLocalRing (BaseRing c) ∧
  IsAdicComplete (maximalIdeal (BaseRing c)) (BaseRing c) ∧
  Height.Normal (BaseRing c) ∧ PrimeGrowth.Three (BaseRing c) ∧
  (∀ r a b d : K, r ≠ 0 →
    Nonempty (Surface.PlaneQuot r a b d (H_c c) ≃ₐ[K]
      Surface.SurfaceQuot (Surface.surf : Chart.Ring3 K))) ∧
  (∀ q : Ideal (BaseRing c), q.IsPrime →
    (RegularAt (equation c) (upstairs c q) ↔ ¬ RingHom.ker (readSection c) ≤ q)) ∧
  ((absolute c).radical = RingHom.ker (singSection c)) ∧
  Nonempty ((S K ⧸ (absolute c).radical) ≃ₐ[K] O K) ∧
  (∀ q, q ∈ Locus c ↔ q = RingHom.ker (readSection c) ∨ q = maximalIdeal (BaseRing c)) ∧
  RingHom.ker (readSection c) < maximalIdeal (BaseRing c)

theorem base_facts (roots : HHPrimitive.Block.RootCondition K)
    (serre : Height.Serre (S K)) (bgm : Surface.BGM K) : BaseFacts c := by
  have complete := Affine.complete_germ c
  rw [eq_maximalIdeal (Affine.germ_maximal c)] at complete
  have closed : Surface.Closed K := fun f h => roots f h.ne'
  exact ⟨noeth c,local_ring c,complete,normal_of_serre c serre,dimension c,
    fun r a b d h => Surface.general_section r a b d bgm closed h c,
    fun _ hp => regular_iff c hp,(common_radical c).2,⟨reducedAbsolute c⟩,
    only_two c,strict_generic c⟩

#print axioms BaseFacts
#print axioms base_facts

end HigherReconstruction.D5Contact.Formal.Geometry.Local

