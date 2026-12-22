import HigherReconstruction.DiagonalSelectedTwTransit
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaLinear21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedCochain21

/-! The singleton component on the original minimal table is a genuine
chain map to the already constructed same normalized cobar complex.
This does not assert that it is a quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobEtaAt21 (st : StrictMinimal (susp J) u m) (n : ℤ) :
    (zeroCode k (susp J)).X n →ₗ[k] (normalizedCobGradedCochain21 u st).X n :=
  ((normalizedCobEtaLinear21 k u).comp
    (Characteristic.Unfold.Fiber k (susp J) (n-1)).subtype).codRestrict
      (normalizedCobIntegralPiece21 k u n) (normalizedCobEtaLinear_integral21 u st n)

theorem normalizedCobEtaAt_read21 (st : StrictMinimal (susp J) u m) (n : ℤ)
    (x : (zeroCode k (susp J)).X n) :
    (normalizedCobEtaAt21 u st n x).val = normalizedCobEtaLinear21 k u x.val :=
  rfl

def normalizedCobEta21 (st : StrictMinimal (susp J) u m) :
    DiagonalTower.Chain (zeroCode k (susp J)) (normalizedCobGradedCochain21 u st) where
  app n := normalizedCobEtaAt21 u st n
  comm n x := by
    have h0 : (zeroCode k (susp J)).d n x = 0 := rfl
    rw [h0,map_zero]
    apply Subtype.ext
    calc
      ((normalizedCobGradedCochain21 u st).d n (normalizedCobEtaAt21 u st n x)).val =
        normalizedCobDifferential21 u st (normalizedCobEtaAt21 u st n x).val :=
        normalizedCobGradedCochain_read21 u st n (normalizedCobEtaAt21 u st n x)
      _ = normalizedCobDifferential21 u st (normalizedCobEtaLinear21 k u x.val) :=
        congrArg (fun z : NormalizedBlockAlgebra21 k u => normalizedCobDifferential21 u st z)
          (normalizedCobEtaAt_read21 u st n x)
      _ = 0 := LinearMap.congr_fun (normalizedCobEtaLinear_closed21 u st) x.val

theorem normalizedCobEta_atom21 (st : StrictMinimal (susp J) u m) (n : ℤ) (i : J n) :
    ((normalizedCobEta21 u st).app n (atom (k:=k) n i)).val =
      projectedCobOneBlock21 (k:=k) u [⟨n,i⟩] := by
  calc
    _ = normalizedCobEtaLinear21 k u (Finsupp.single ⟨n,i⟩ 1) :=
      normalizedCobEtaAt_read21 u st n (atom (k:=k) n i)
    _ = _ := (normalizedCobEtaLinear_single21 u ⟨n,i⟩ (1:k)).trans (one_smul _ _)

theorem normalizedCobEta_unit21 (j : J 0) (st : StrictMinimal (susp J) ⟨0,j⟩ m) :
    ((normalizedCobEta21 ⟨0,j⟩ st).app 0 (atom (k:=k) 0 j)).val = 1 :=
  (normalizedCobEta_atom21 ⟨0,j⟩ st 0 j).trans (projectedCobOneBlock_unit21 (k:=k) ⟨0,j⟩)

#print axioms normalizedCobEtaAt_read21
#print axioms normalizedCobEta21
#print axioms normalizedCobEta_atom21
#print axioms normalizedCobEta_unit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
