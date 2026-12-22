import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21

/-! All six ordinary relative relation generators are homogeneous for
the native parity: each local vertex has integer degree zero, and a
nonempty block and its endpoint absorption receive the same scalar.
Only parity (not raw D) is factored here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeRawVertexParity21 (i : Slot.{0}) :
    rawCobParity21 K (relativeRawDegreeIndex21 S)
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) =
        bareCobOneBlock21 K [relativeRawUnitLetter21 S i] := by
  have hdegree : susp (relativeRawDegreeIndex21 S) (relativeRawUnitLetter21 S i) = -1 :=
    (relativeRawLabelEquiv_degree21 S (S.unitLabel i)).trans rfl
  have h0 : degree (susp (relativeRawDegreeIndex21 S)) [relativeRawUnitLetter21 S i] + 1 = 0 := by
    simp [degree,hdegree]
  have hs := congrArg (koszulSign K) h0
  have hz : koszulSign K 0 = 1 := rfl
  rw [bareCobOneBlock21,dif_neg (List.cons_ne_nil _ _),rawCobParity_block21,hs,hz,one_smul]

private theorem relativeProjectedParity_zeroBlock21 (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (h : RelativeNormalBlockRel21 S K (bareBlock21 K b) 0) :
    relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) (bareBlock21 K b)) =
      relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) 0) := by
  have hz : relativeNormalBlockMk21 S K (bareBlock21 K b) = 0 :=
    (relativeNormalBlockMk_rel21 S K h).trans (map_zero _)
  rw [rawCobParity_block21,map_smul,hz,smul_zero,map_zero,map_zero]

theorem relativeProjectedRawParity_respectsRel21 {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RelativeNormalBlockRel21 S K x y) :
    relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) x) =
      relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) y) := by
  let μ := relativeNormalBlockMk21 S K
  let σ := rawCobParity21 K (relativeRawDegreeIndex21 S)
  change μ (σ x) = μ (σ y)
  cases h with
  | vertex i =>
    rw [map_mul,relativeRawVertexParity21 S K i]
    exact relativeNormalBlockMk_rel21 S K (.vertex i)
  | orthogonal i j hne =>
    rw [map_mul,relativeRawVertexParity21 S K i,relativeRawVertexParity21 S K j,map_zero]
    exact relativeNormalBlockMk_rel21 S K (.orthogonal i j hne)
  | left i j b hp =>
    let u := bareCobOneBlock21 K [relativeRawUnitLetter21 S i]
    let t := bareBlock21 K b
    let s := koszulSign K (degree (susp (relativeRawDegreeIndex21 S)) b.val + 1)
    have hu : σ u = u := relativeRawVertexParity21 S K i
    have ht : σ t = s • t := rawCobParity_block21 b
    change μ (σ (u*t)) = μ (σ t)
    calc
      _ = s • μ (u*t) := by rw [map_mul,hu,ht,mul_smul_comm,map_smul]
      _ = s • μ t := congrArg (fun z : RelativeNormalBlockAlgebra21 S K => s • z)
        (relativeNormalBlockMk_rel21 S K (.left i j b hp))
      _ = _ := by rw [ht,map_smul]
  | right i j b hp =>
    let u := bareCobOneBlock21 K [relativeRawUnitLetter21 S j]
    let t := bareBlock21 K b
    let s := koszulSign K (degree (susp (relativeRawDegreeIndex21 S)) b.val + 1)
    have hu : σ u = u := relativeRawVertexParity21 S K j
    have ht : σ t = s • t := rawCobParity_block21 b
    change μ (σ (t*u)) = μ (σ t)
    calc
      _ = s • μ (t*u) := by rw [map_mul,hu,ht,smul_mul_assoc,map_smul]
      _ = s • μ t := congrArg (fun z : RelativeNormalBlockAlgebra21 S K => s • z)
        (relativeNormalBlockMk_rel21 S K (.right i j b hp))
      _ = _ := by rw [ht,map_smul]
  | off b hp => exact relativeProjectedParity_zeroBlock21 S K b (.off b hp)
  | high i b hu hl => exact relativeProjectedParity_zeroBlock21 S K b (.high i b hu hl)

def relativeNormalParity21 : RelativeNormalBlockAlgebra21 S K →ₐ[K] RelativeNormalBlockAlgebra21 S K :=
  RingQuot.liftAlgHom K ⟨(relativeNormalBlockMk21 S K).comp (rawCobParity21 K (relativeRawDegreeIndex21 S)),
    fun _ _ h => relativeProjectedRawParity_respectsRel21 S K h⟩

theorem relativeNormalParity_mk21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalParity21 S K (relativeNormalBlockMk21 S K x) =
      relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) x) := by
  change relativeNormalParity21 S K (RingQuot.mkAlgHom K (RelativeNormalBlockRel21 S K) x) = _
  rw [relativeNormalParity21, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact AlgHom.comp_apply _ _ _

#print axioms relativeRawVertexParity21
#print axioms relativeProjectedRawParity_respectsRel21
#print axioms relativeNormalParity21
#print axioms relativeNormalParity_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
