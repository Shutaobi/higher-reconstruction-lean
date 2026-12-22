import HigherReconstruction.DiagonalBRTVLiteralKnorrerTensorTowerLabels21
import HigherReconstruction.DiagonalBRTVActualCanonicalKnorrerSupportedPerf21

/-! A concrete original label comparison for the actual whole
equivalence of 5734. For the given, independently fixed factor labels
A and B, match their *literal* padded entry cokernels over the one
common ring R_pad; the right module is taken using exactly e.
The route then carries their original MCM objects in the prescribed
perfect models. This is not an assertion that arbitrary labels match,
or that a given stabilized equivalence carries residue to residue. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita Hyperbolic SYStalk.OmegaCup31
universe u
variable {k I J R R' : Type u} [Field k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing R'] [Algebra k R'] [IsLocalRing R']
variable {F : P k I} {G : P k J} {m n : ℕ}
variable [IsLocalRing (rings F m)]
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalKnorrerWholeEntryCarriesOfLiteralPaddedIso21
    (s : Fibre k R F) (t : Fibre k R' G)
    (a : Affine F) (b : Affine G)
    (pL : ConstructedProjectiveQuartetInputs31 s) (pR : ConstructedProjectiveQuartetInputs31 t)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (sqF : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sqG : G ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (e : rings F m ≃ₐ[k] rings G n)
    (padL : ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)))
    (padR : ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv (F := iterate G n) e))
    (A : Z2.Factor (P k I) F) (B : Z2.Factor (P k J) G)
    (iso : let L := Fibre.ofEquiv (F := iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)
           let N := Fibre.ofEquiv (F := iterate G n) e
           (L.entryCok (literalKnorrerTensorTowerLabel21 (ULift.up A) m).down).M ≃ₗ[rings F m]
             (N.entryCok (literalKnorrerTensorTowerLabel21 (ULift.up B) n).down).M)
    (period : Periodicity k) (P : PerfModel (S₀).model) (Q : PerfModel (T₀).model) :
    (actualCanonicalKnorrerWholePerf21 s t a b pL pR hF hG sqF sqG e padL padR period P Q).equiv.carries
      (P.yoneda.obj ((S₀).coh.atModule (s.entryCok A)))
      (Q.yoneda.obj ((T₀).coh.atModule (t.entryCok B))) := by
  let L := Fibre.ofEquiv (F := iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)
  let N := Fibre.ofEquiv (F := iterate G n) e
  let X : Z2.Label (iterate F m) := literalKnorrerTensorTowerLabel21 (ULift.up A) m
  let Y : Z2.Label (iterate G n) := literalKnorrerTensorTowerLabel21 (ULift.up B) n
  let C := canonicalKnorrerCommon21 e hF hG padL padR
  let a' : Affine (iterate F m) := affine (iterate_nz hF m)
  let b' : Affine (iterate G n) := affine (iterate_nz hG n)
  let x := C.singular.coh.atModule (L.entryCok X.down)
  let y := C.singular.coh.atModule (N.entryCok Y.down)
  have hl : (C.left.forward a').carries x X := (padL.entry31 a') a' X.down
  have hr : (C.right.forward b').carries y Y := (padR.entry31 b') b' Y.down
  obtain ⟨hxy⟩ := C.singular.coh.matching (X:=L.entryCok X.down) (Y:=N.entryCok Y.down) iso
  have hr' : (C.right.forward b').carries x Y :=
    (C.right.forward b').replete hxy.rev (Table.Match.refl _ Y) hr
  have uL : (tower period hF sqF m).carries (ULift.up A) X :=
    literalKnorrerTensorTower_carries21 period hF sqF (ULift.up A) m
  have uR : (tower period hG sqG n).carries (ULift.up B) Y :=
    literalKnorrerTensorTower_carries21 period hG sqG (ULift.up B) n
  have hleft : ((pL.orlov31 a).forward a).carries
      ((S₀).coh.atModule (s.entryCok A)) (ULift.up A) := (pL.entry31 a) a A
  have hright : ((pR.orlov31 b).forward b).carries
      ((T₀).coh.atModule (t.entryCok B)) (ULift.up B) := (pR.entry31 b) b B
  let r := compare_full period hF hG sqF sqG C (pL.orlov31 a) (pR.orlov31 b)
  have hraw : r.carries ((S₀).coh.atModule (s.entryCok A))
      ((T₀).coh.atModule (t.entryCok B)) :=
    ⟨ULift.up B,⟨ULift.up A,hleft,⟨x,⟨X,uL,hl⟩,⟨Y,hr',uR⟩⟩⟩,hright⟩
  exact r.onPerfect_tracks (singular_ready hF sqF (pL.orlov31 a)) P Q hraw

#print axioms actualCanonicalKnorrerWholeEntryCarriesOfLiteralPaddedIso21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
