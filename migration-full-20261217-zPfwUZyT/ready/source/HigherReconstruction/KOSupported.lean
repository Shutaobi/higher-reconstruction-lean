import HigherReconstruction.KOSelect
import HigherReconstruction.KOPoint
import HigherReconstruction.DiagonalBRTVEligible

/-! §3.2 before the field change. Both generators are in the original
enhanced category. The regular object of E′ is matched through the
given equivalence, not replaced by some other compact generator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery PointRecovery.Morita HHPrimitive
open Axis.MatrixBar.FirstJet
universe u w w'
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type u} [Field k] [CharZero k]
    {I I' : Type u} {J : Type w} {J' : Type w'}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [Fintype J'] {A : Split k I J} {B : Split k I' J'}
    {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
    {S : Singularity k R₀} {S' : Singularity k R₁}
    (U : Singularity.Comparison A e S) (V : Singularity.Comparison B e' S')
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)

abbrev endAtPoint (A : Split k I J) :=
  Assemble.dg ((free A.normalized.potential).dg.atLabel (point A.normalized.chart.hb))

namespace Singularity.Comparison

include U nz in
theorem finite_mark (n : ℤ) :
    FiniteDimensional k (S.supported.dg.Hom S.marked S.marked n) :=
  ((U.through nz).fin (U.marks nz) n).mp
    (FibreSize.finite A.normalized.chart.hb (point A.normalized.chart.hb) n)

include U nz in
theorem compare_mark : Nonempty (COS.Zigzag (endAtPoint A)
    (Assemble.dg (S.supported.dg.atLabel S.marked))) := by
  have z := Assemble.pointed (U.through nz) (U.marks nz)
  exact z

/-- The hypothesis is the unmarked dg Morita equivalence of §2.1(i), oriented
from the primed to the unprimed side as in the ground-field paragraph.
The output includes both literal strict dg zigzags from the Koszul point
algebras into the two diagonal corners of the very same enhancement. -/
theorem selected_pair (p : OnPerfect S'.supported S.supported) :
    ∃ T : S.supported.Obj,
      Selected (p.descend (V.eligible nz') (U.eligible nz)) S'.marked S.marked T ∧
      Nonempty (COS.Zigzag (endAtPoint A) (Assemble.dg (S.supported.dg.atLabel S.marked))) ∧
      Nonempty (COS.Zigzag (endAtPoint B) (Assemble.dg (S.supported.dg.atLabel T))) := by
  let r := p.descend (V.eligible nz') (U.eligible nz)
  obtain ⟨T,hT⟩ := r.select_regular S'.marked S.marked S'.generates S.generates
    (V.finite_mark nz') (U.finite_mark nz)
  exact ⟨T,hT,U.compare_mark nz,⟨(V.compare_mark nz').some.concat hT.ends.some⟩⟩

#print axioms finite_mark
#print axioms compare_mark
#print axioms selected_pair
end Singularity.Comparison
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
