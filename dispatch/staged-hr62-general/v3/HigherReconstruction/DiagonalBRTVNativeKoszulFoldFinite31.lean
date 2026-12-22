import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Module.Projective

/-! The full folded carrier is a retract of its literal finite interval
of nonzero components. This supplies actual finiteness and, termwise
projectively, actual projectivity of the very same Fold carrier. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev foldWindowIndex31 := Fin ((A.base.upper-A.base.lower+1).toNat)

abbrev foldWindowDegree31 (i : foldWindowIndex31 A) : ℤ := A.base.lower+(i.val:ℤ)

def foldWindowIndexOf31 (i : ℤ) (h : A.base.lower ≤ i ∧ i ≤ A.base.upper) :
    foldWindowIndex31 A :=
  ⟨(i-A.base.lower).toNat,by
    change (i-A.base.lower).toNat < (A.base.upper-A.base.lower+1).toNat
    omega⟩

theorem foldWindowDegree_of31 (i : ℤ) (h : A.base.lower ≤ i ∧ i ≤ A.base.upper) :
    foldWindowDegree31 A (foldWindowIndexOf31 A i h) = i := by
  change A.base.lower+((i-A.base.lower).toNat:ℤ)=i
  omega

abbrev foldWindowCarrier31 := ⨁ i : foldWindowIndex31 A, A.base.cochain.X (foldWindowDegree31 A i)

abbrev foldWindowIn31 (i : foldWindowIndex31 A) :
    A.base.cochain.X (foldWindowDegree31 A i) →ₗ[P k I] foldWindowCarrier31 A :=
  DirectSum.lof (P k I) (foldWindowIndex31 A) (fun j => A.base.cochain.X (foldWindowDegree31 A j)) i

def foldWindowPack31 : foldWindowCarrier31 A →ₗ[P k I] foldTotalCarrier31 A :=
  DirectSum.toModule (P k I) (foldWindowIndex31 A) _ fun j => foldTotalIn31 A (foldWindowDegree31 A j)

theorem foldWindowPack_on31 (j : foldWindowIndex31 A) (x : A.base.cochain.X (foldWindowDegree31 A j)) :
    foldWindowPack31 A (foldWindowIn31 A j x) = foldTotalIn31 A (foldWindowDegree31 A j) x :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : foldWindowIndex31 A => A.base.cochain.X (foldWindowDegree31 A j))
    (φ:=fun j => foldTotalIn31 A (foldWindowDegree31 A j)) j x

def foldWindowPiece31 (i : ℤ) : A.base.cochain.X i →ₗ[P k I] foldWindowCarrier31 A :=
  if hi : A.base.lower ≤ i ∧ i ≤ A.base.upper then
    (foldWindowIn31 A (foldWindowIndexOf31 A i hi)).comp
      (castComponent A.base (foldWindowDegree_of31 A i hi).symm)
  else 0

def foldWindowUnpack31 : foldTotalCarrier31 A →ₗ[P k I] foldWindowCarrier31 A :=
  DirectSum.toModule (P k I) ℤ _ (foldWindowPiece31 A)

theorem foldWindowUnpack_on31 (i : ℤ) (x : A.base.cochain.X i) :
    foldWindowUnpack31 A (foldTotalIn31 A i x) = foldWindowPiece31 A i x :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=foldWindowPiece31 A) i x

theorem foldWindow_pack_cancel31 :
    (foldWindowPack31 A).comp (foldWindowUnpack31 A) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldWindowPack31 A (foldWindowUnpack31 A (foldTotalIn31 A i x)) = foldTotalIn31 A i x
  rw [foldWindowUnpack_on31]
  by_cases hi : A.base.lower ≤ i ∧ i ≤ A.base.upper
  · rw [foldWindowPiece31,dif_pos hi,LinearMap.comp_apply,foldWindowPack_on31]
    exact foldTotalIn_cast31 A (foldWindowDegree_of31 A i hi).symm x
  · have ho : i < A.base.lower ∨ A.base.upper < i := by omega
    have hx : x=0 := A.base.outside_zero i ho x
    simp only [foldWindowPiece31,dif_neg hi,LinearMap.zero_apply,hx,map_zero]

theorem foldTotal_finite31 : Module.Finite (P k I) (foldTotalCarrier31 A) := by
  letI : ∀ j : foldWindowIndex31 A, Module.Finite (P k I) (A.base.cochain.X (foldWindowDegree31 A j)) :=
    fun j => A.base.finiteTerm (foldWindowDegree31 A j)
  let e : foldWindowCarrier31 A ≃ₗ[P k I] (∀ j : foldWindowIndex31 A, A.base.cochain.X (foldWindowDegree31 A j)) :=
    DFinsupp.linearEquivFunOnFintype
  letI : Module.Finite (P k I) (foldWindowCarrier31 A) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  apply Module.Finite.of_surjective (foldWindowPack31 A)
  intro z
  exact ⟨foldWindowUnpack31 A z,LinearMap.congr_fun (foldWindow_pack_cancel31 A) z⟩

theorem foldTotal_projective31
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    Module.Projective (P k I) (foldTotalCarrier31 A) := by
  letI : Module.Projective (P k I) (foldWindowCarrier31 A) :=
    @Module.instProjectiveDFinsupp (P k I) _ (foldWindowIndex31 A)
      (fun j => A.base.cochain.X (foldWindowDegree31 A j)) _ _
      (fun j => hA (foldWindowDegree31 A j))
  exact Module.Projective.of_split (foldWindowUnpack31 A) (foldWindowPack31 A) (foldWindow_pack_cancel31 A)

#print axioms foldWindowDegree_of31
#print axioms foldWindow_pack_cancel31
#print axioms foldTotal_finite31
#print axioms foldTotal_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
