import HigherReconstruction.MKOrigin
import HigherReconstruction.DiagonalSelectedTwMixed
/-!
# Literal parity entries from the original chosen matrix category
No comparison for all presentations of the same quotient is required.
The chosen Orlov route and the cokernel comparison are used without
changing the singularity category or its module functor.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic
open BRTV
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 190000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [DecidableEq I] [Fintype I] {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)

local notation "P₀" => Fibre.ofEquiv E.coords
local notation "idc" => Singularity.FullSource.closed E.sing

/-- Use the same raw factorizations on both sides. -/
def ordinary_orlov : Orlov (P₀) p.singular (ordinary E.F) where
  forward a := (p.orlov.forward a).trans
    ((p.matrix.raw idc).symm.trans ((ordinary E.F).raw idc))

omit [IsLocalRing R] [DecidableEq I] in
theorem ordinary_coker : p.ordinary_orlov.Coker := by
  intro a V
  exact ⟨_,p.coker a V,V,p.matrix.raw_at idc V,(ordinary E.F).raw_at idc V⟩

omit [IsLocalRing R] [DecidableEq I] in
/-- Full entry normalization, *including* entries not presented as
the fold of an already selected factorization. -/
theorem ordinary_entry : p.ordinary_orlov.Entry := by
  intro a Q
  obtain ⟨m⟩ := p.singular.coh.matching (X:=(P₀).cokernel Q.realize)
    (Y:=(P₀).entryCok (Z2.fold Q.realize)) ((P₀).isoCok Q.realize)
  rw [← Q.left]
  exact (p.ordinary_orlov.forward a).replete m
    (Table.Match.refl _ _) (p.ordinary_coker a Q.realize)

def full_source (pv : Koszul (P₀) p.singular) : Singularity.FullSource (P₀) p.singular :=
  ⟨p.ordinary_orlov,p.ordinary_entry,pv⟩

variable [CharZero k] (m : Morse k)
def adjusted_source (t : p.Normalization m) :
    Singularity.Comparison (E.split m) (E.chart m) p.singular :=
  ⟨t.comparison,t.coker,t.pv⟩

#print axioms ordinary_orlov
#print axioms ordinary_coker
#print axioms ordinary_entry
#print axioms full_source
#print axioms adjusted_source
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
