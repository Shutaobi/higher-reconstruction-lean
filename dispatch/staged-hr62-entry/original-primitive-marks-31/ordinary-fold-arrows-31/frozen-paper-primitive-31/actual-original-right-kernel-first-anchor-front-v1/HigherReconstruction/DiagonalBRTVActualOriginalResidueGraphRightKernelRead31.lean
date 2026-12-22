import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkActualCochainRestriction31

/-! The actual strict right-kernel hypothesis forces the raw
coefficient on each literal right word to be zero. This does
not use a vanishing class or the simultaneous left kernel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {s t : Unit} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

theorem originalResidueGraphRightKernel_read31 {X Z : S.supported.Obj}
    (f : multilinearTerms31 (G) r)
    (hf : actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r f=0)
    (W : Table.Walk (D) X Z) (h : W.deg+r=n) :
    rawCoeff31 f.val (W.map (J)) (by rw [deg_map,h]) = 0 := by
  let A : (D).Embedding (G) := (J)
  let q : Total A := Hoch.right_total (F)
  let E : RawTerms31 (D) r →ₗ[k] ((D).hom X Z).X n := rawCoeffEval31 W h
  have hv : rawPull31 q r f.val = 0 :=
    congrArg (fun b : multilinearTerms31 (D) r => b.val) hf
  have hz : rawCoeff31 (rawPull31 q r f.val) W h = 0 :=
    (congrArg E hv).trans (map_zero E)
  have hp : A.push X Z n (rawCoeff31 (rawPull31 q r f.val) W h) =
      rawCoeff31 f.val (W.map (J)) (by rw [deg_map,h]) :=
    rawPull31_fits q f.val W h
  exact hp.symm.trans ((congrArg (A.push X Z n) hz).trans (map_zero (A.push X Z n)))

#print axioms originalResidueGraphRightKernel_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
