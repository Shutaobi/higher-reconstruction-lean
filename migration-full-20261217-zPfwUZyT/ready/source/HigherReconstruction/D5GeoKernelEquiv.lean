import HigherReconstruction.D5GeoKernelChoice
import HigherReconstruction.D5GeoKernelWindow
/-! The orbits (as sets, not just elements) are intrinsic to the
unmarked algebra path: a genuine action of automorphisms on the
submodule, and no separate H⁰ iso as an assumption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open ResidueDual.Series
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (D : Pack k A) {X Y : Subs D}

theorem family_eq : family D X = family D Y ↔ Y ∈ family D X := by
  letI := action D
  rw [eq_comm]
  exact MulAction.orbit_eq_iff

theorem family_disjoint : Disjoint (family D X) (family D Y) ↔ Y ∉ family D X := by
  letI := action D
  rw [Set.disjoint_left]
  constructor
  · exact fun h mem => h mem (MulAction.mem_orbit_self Y)
  · intro h Z x y
    exact h ((family_eq D).mp (((family_eq D).mpr x).trans ((family_eq D).mpr y).symm))

end First
end HigherReconstruction.D5Contact.Formal.Geometry
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open HHPrimitive PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
variable {k : Type u} [Field k] {Λ Γ A : Type u} [Ring Λ] [Ring Γ] [Ring A]
  [Algebra k Λ] [Algebra k Γ] [Algebra k A]
  (W : HAdjoin.Data k Λ)
  (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  (F : Pack k W.words.fragment.H0) (G : Pack k Z.words.fragment.H0)
  {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))
  (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice)
  (D : Pack k A) (α : W.words.fragment.H0 ≃ₐ[k] A)
  (δ : Z.words.fragment.H0 ≃ₐ[k] A)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 7500


theorem orbit_first :
    family D (line W F p u₁ D α) = family D (line Z G q u₂ D δ) ↔
      Nonempty (COS.Zigzag (window W) (window Z)) := by
  rw [family_eq,in_family,orbit_iff,←unmarked_window]
  exact exists_congr fun φ => (first_pack W Z φ F G p q u₁ u₂).symm

end First
end HigherReconstruction.D5Contact.Formal.Geometry
