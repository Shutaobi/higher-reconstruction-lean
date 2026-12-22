import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarOneBlockDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLeibniz21
import HigherReconstruction.HHBarElevFiber

/-! On the original letter space take the actual projected one-block
map after the singleton tensor inclusion. Close it on finite support
and check the precise degree shift for the old homogeneous Fiber. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobEtaLinear21 (k : Type) [Field k] (u : Sigma J) :
    Letters k (Sigma J) →ₗ[k] NormalizedBlockAlgebra21 k u :=
  (projectedCobOneBlockLinear21 (k:=k) u).comp BarTriangular.letter

theorem normalizedCobEtaLinear_single21 (a : Sigma J) (r : k) :
    normalizedCobEtaLinear21 k u (Finsupp.single a r) =
      r • projectedCobOneBlock21 (k:=k) u [a] := by
  change projectedCobOneBlockLinear21 (k:=k) u (letter (Finsupp.single a r)) = _
  rw [letter_single,map_smul,projectedCobOneBlockLinear_word21]

theorem normalizedCobEtaLinear_closed21 (st : StrictMinimal (susp J) u m) :
    (normalizedCobDifferential21 u st).comp (normalizedCobEtaLinear21 k u) = 0 := by
  apply Finsupp.lhom_ext
  intro a r
  let d := normalizedCobDifferential21 u st
  let b : NonemptyBlock21 J := ⟨[a],by simp⟩
  have hb : d (projectedCobOneBlock21 (k:=k) u [a]) = 0 := by
    calc
      _ = d (normalizedBlock21 (k:=k) u b) :=
        congrArg (fun z : NormalizedBlockAlgebra21 k u => d z)
          (projectedCobOneBlock_nonempty21 u [a] b.property)
      _ = projectedCobBlockDifferential21 u m [a] := normalizedCobDifferential_block21 u st b
      _ = 0 := projectedCobBlockDifferential_singleton21 u m st.minimal a
  change d (normalizedCobEtaLinear21 k u (Finsupp.single a r)) = 0
  rw [normalizedCobEtaLinear_single21,map_smul,hb,smul_zero]

theorem normalizedCobEtaLinear_integral21 (st : StrictMinimal (susp J) u m) (n : ℤ)
    (x : Characteristic.Unfold.Fiber k (susp J) (n-1)) :
    normalizedCobEtaLinear21 k u x.val ∈ normalizedCobIntegralPiece21 k u n := by
  have hx : ∀ a ∈ x.val.support, susp J a = n-1 :=
    Characteristic.Unfold.fiber_iff.mp x.property
  have hx' : letter x.val ∈ BarTriangular.Homogeneous k (susp J) (n-1) := letter_grade hx
  change projectedCobOneBlockLinear21 (k:=k) u (letter x.val) ∈ normalizedCobIntegralPiece21 k u n
  simpa only [sub_add_cancel] using projectedCobOneBlockLinear_integral21 u st hx'

#print axioms normalizedCobEtaLinear_single21
#print axioms normalizedCobEtaLinear_closed21
#print axioms normalizedCobEtaLinear_integral21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
