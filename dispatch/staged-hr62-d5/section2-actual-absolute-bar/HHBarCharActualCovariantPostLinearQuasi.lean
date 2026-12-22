import HigherReconstruction.HHBarCharActualCovariantHomConeQuasi
import HigherReconstruction.DiagonalAcyclic

/-! Propagate acyclicity of maps into the actual covariant module cone
to the cone of literal postcomposition. No assumption on acyclicity
of the probe module or of the two original target modules is made. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalTriangle

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

theorem actualPostLinear_quasi_of_covariantConeAcyclic
    (h : Acyclic (maps P (coneOf f))) : Quasi (postLinear P f) :=
  (acyclic_iff_cone (postLinear P f)).mp
    (h.of_quasi (actualCovariantHomConeChain (P:=P) f)
      (actualCovariantHomConeChain_quasi (P:=P) f))

#print axioms actualPostLinear_quasi_of_covariantConeAcyclic
end HigherReconstruction.DiagonalEnriched
