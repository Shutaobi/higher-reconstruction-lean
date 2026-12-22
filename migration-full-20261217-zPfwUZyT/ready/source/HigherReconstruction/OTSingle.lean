import HigherReconstruction.OTFamily
import HigherReconstruction.OTQuotient
import HigherReconstruction.OTFinal

/-!
# §7.3 singleton orbit quotient for a nonempty geometric subfamily
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open PCDual.GZ.Jacobi.Weights
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHPrimitive PeifferLinear PeifferBridge TwoTerm
open FiniteQuotient.Recognition
variable {k : Type} [Field k]
open ResidueDual Series FiniteQuotient
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite

open Standard
attribute [local instance] neActual
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000


namespace OrbitSide

variable {A L : Type} [Ring A] [Algebra k A] [Fintype L] [CharZero k]
    (K : Series.Pack k A) (P : OrbitSide k → Prop)
    (ρ : MinPres k L A) {w : L → ℕ} (hw : ∀ j, 0 < w j)
    (hom : Homogeneous w (Chain.kernel ρ)) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)

include hw hom ch nul in
theorem transitive (x y : family K P) :
    ∃ σ : A ≃ₐ[k] A, K.chart.pushed K.chart σ x.val = y.val := by
  obtain ⟨X,_,α,hx⟩ := x.property
  obtain ⟨Y,_,β,hy⟩ := y.property
  obtain ⟨_,z,σ,_,e⟩ := common_hh3_orbit X.B Y.B X.res Y.res X.p Y.p α β ρ hw hom ch nul
    X.f Y.f X.u Y.u
  exact ⟨σ,by rw [←hx,←hy]; exact e K⟩

include hw hom ch nul in
theorem singleton (ne : (family K P).Nonempty) :
    Nonempty (K.chart.orbitQuotient (family K P) ≃ Unit) :=
  Parameter.orbit_one K.chart _ (transitive K P ρ hw hom ch nul) ne

#print axioms transitive
#print axioms singleton
end OrbitSide
end HigherReconstruction.PeifferBar.Adjoined
