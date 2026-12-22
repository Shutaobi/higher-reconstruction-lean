import HigherReconstruction.PeifferNodeGround
import HigherReconstruction.PeifferNodeComplete

/-! # The ground package for the actual node and its odd module -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]
set_option maxHeartbeats 1200000

private abbrev antiModule {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (r : Reflection k S) : Module r.base r.anti := inferInstance

private theorem antiTower {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (r : Reflection k S) : IsScalarTower k r.base r.anti := inferInstance

def ground : Ground k where
  R := Fixed k
  ringR := inferInstance
  algR := inferInstance
  locR := fixed_local k
  domR := fixed_domain k
  noeR := fixed_noetherian k
  completeR := Cech.node_complete k
  onto := residue_onto k
  G := (reflection k).anti
  addG := inferInstance
  spaceG := inferInstance
  moduleG := antiModule (reflection k)
  towerG := antiTower (reflection k)
  finiteG := (reflection k).finite
  nzG := Reflection.nonzero (axes k)
  nofree := Reflection.no_free (axes k)
  computed := nodeComputed k

def presentation : Surface k ≃ₐ[k] (ground k).R := hypersurface k

#print axioms ground
#print axioms presentation
end HigherReconstruction.ResidueDual.Node

