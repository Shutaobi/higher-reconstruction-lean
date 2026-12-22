import D5ActualPublishedClosedFibreSameUSectionProjectorMatrix
import D5ActualPublishedClosedFibreSameOldUMarkedOnStructureSections

/-! Coefficients of the original extending O mark in the same-U
kernel's actual chosen finite free split. The literal old j,p are
transported along its actual rho and right-unit scalar comparison.
In particular the column is fixed by the projector and its row
pairs to one, without choosing any distinguished free index. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct BigOperators
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty) (D : NativeActualOriginalKarMarkedChoice U)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Aσ" => NativeD5OriginalKappaOldWindowRing K Iσ
local notation "Bσ" => NativeD5OriginalKappaFibreWindowRing K c i hi Iσ
local notation "Mσ" => NativeD5OriginalKappaOldWindowUSections K U Iσ
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
local notation "eσ" => nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi Iσ
local notation "jσ" => nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D Iσ
local notation "pσ" => nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D Iσ

def nativeD5OriginalKappaSameULocalMarkColumn : Fin ((Fσ).n) → Bσ :=
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  (Fσ).inclusion (jσ ((eσ).symm 1))

def nativeD5OriginalKappaSameULocalMarkRow : Fin ((Fσ).n) → Bσ :=
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  fun k => eσ (pσ ((Fσ).projection (Pi.single k 1)))

theorem nativeD5OriginalKappaSameULocalMarkColumn_fixed (j : Fin ((Fσ).n)) :
    (∑ k : Fin ((Fσ).n), (Fσ).scalarMatrix j k *
      nativeD5OriginalKappaSameULocalMarkColumn K U c i hi pt s hs D k) =
        nativeD5OriginalKappaSameULocalMarkColumn K U c i hi pt s hs D j := by
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  let F := Fσ
  let x : Bσ ⊗[Aσ] Mσ := jσ ((eσ).symm 1)
  let v : Fin F.n → Bσ := F.inclusion x
  change (∑ k : Fin F.n, F.scalarMatrix j k * v k) = v j
  exact (F.scalarMatrix_apply v j).trans
    (congrArg (fun z : Bσ ⊗[Aσ] Mσ => F.inclusion z j) (DFunLike.congr_fun F.split x))

theorem nativeD5OriginalKappaSameULocalMarkRowColumn :
    (∑ k : Fin ((Fσ).n), nativeD5OriginalKappaSameULocalMarkRow K U c i hi pt s hs D k *
      nativeD5OriginalKappaSameULocalMarkColumn K U c i hi pt s hs D k) = 1 := by
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  let F := Fσ
  let x : Bσ ⊗[Aσ] Mσ := jσ ((eσ).symm 1)
  let v : Fin F.n → Bσ := F.inclusion x
  let p : (Bσ ⊗[Aσ] Mσ) →ₗ[Bσ] Bσ := (eσ).toLinearMap.comp pσ
  let q : (Fin F.n → Bσ) →ₗ[Bσ] Bσ := p.comp F.projection
  let u := Pi.basisFun Bσ (Fin F.n)
  have hu (k : Fin F.n) : u k = Pi.single k 1 := Pi.basisFun_apply Bσ (Fin F.n) k
  have hsum : (∑ k : Fin F.n, v k • u k) = v := by
    simpa only [u, Pi.basisFun_repr] using u.sum_repr v
  change (∑ k : Fin F.n, q (Pi.single k 1) * v k) = 1
  calc
    _ = ∑ k : Fin F.n, v k • q (u k) := by
      apply Finset.sum_congr rfl
      intro k _
      change q (Pi.single k 1) * v k = v k * q (u k)
      rw [hu k]
      exact mul_comm _ _
    _ = q (∑ k : Fin F.n, v k • u k) := by rw [map_sum]; simp only [map_smul]
    _ = q v := congrArg (fun z : Fin F.n → Bσ => q z) hsum
    _ = p x :=
      congrArg (fun z : Bσ ⊗[Aσ] Mσ => p z) (DFunLike.congr_fun F.split x)
    _ = 1 := nativeD5OriginalKappaFibreMarked_onStructureSections_split c i hi D 1

#print axioms nativeD5OriginalKappaSameULocalMarkColumn
#print axioms nativeD5OriginalKappaSameULocalMarkRow
#print axioms nativeD5OriginalKappaSameULocalMarkColumn_fixed
#print axioms nativeD5OriginalKappaSameULocalMarkRowColumn
end HigherReconstruction.D5ActualAffine
end
