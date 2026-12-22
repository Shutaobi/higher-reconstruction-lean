import HigherReconstruction.HHBarCharHExtUnaryPost
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
namespace Taylor
variable {A B C : Type*} {g : A → ℤ} {h : B → ℤ} {m : List A → Letters k A}
    {r : List B → Letters k B} {f : List A → Letters k B}
def strict (u : Letters k A →ₗ[k] Letters k B) (w : List A) : Letters k B :=
  u (corestrict (word w))

theorem diagonal_expand (u : Letters k A →ₗ[k] Letters k B) :
    expand (strict u) = (diagonal u).toLinearMap := by
  apply HHBarMap.ext_word
  intro w
  rw [expand_word,cuts,List.map_cons,List.sum_cons,AlgHom.toLinearMap_apply,diagonal_word]
  have e : ((atoms w).map (BarTriangular.letter ∘ strict u)).prod =
      (w.map fun i => BarTriangular.letter (u (Finsupp.single i 1))).prod := by
    simp [atoms,List.map_map,Function.comp_def,strict,corestrict_word]
  rw [e,add_eq_left]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have h : ∃ l ∈ p, l.length ≠ 1 := by
    by_contra! he
    have e : p.flatten.length = p.length := by
      clear hx hp
      induction p with
      | nil => rfl
      | cons l p ih =>
        rw [List.flatten_cons,List.length_append,he l List.mem_cons_self,ih
          (fun b hb => he b (List.mem_cons_of_mem _ hb)),List.length_cons,add_comm]
    have t := (cut_blocks (show p ∈ cuts w from List.mem_cons_of_mem _ hp)).1
    rw [t] at e
    exact (otherCuts_short hp).ne e.symm
  obtain ⟨l,hl,ne⟩ := h
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨l,hl,?_⟩
  match l with
  | [] | _::_::_ => simp [strict,corestrict_word]
  | [_] => exact (ne rfl).elim

theorem strict_graded (u : Letters k A →ₗ[k] Letters k B)
    (e : ∀ i j, j ∈ (u (Finsupp.single i 1)).support → h j = g i) :
    Graded g h (strict u) := by
  intro w nw i hi
  match w with
  | [] => contradiction
  | [j] =>
    simp only [strict,corestrict_word] at hi
    simpa [BarTriangular.degree] using e j i hi
  | _::_::_ => simp [strict,corestrict_word] at hi

open HigherReconstruction.BarMarked HigherReconstruction.BarNormalizedDefect

def transfer (u : Letters k A ≃ₗ[k] Letters k B) (r : List B → Letters k B)
    (w : List A) : Letters k A := u.symm (taylor r (diagonal u.toLinearMap (word w)))

theorem transfer_eval (u : Letters k A ≃ₗ[k] Letters k B) (r : List B → Letters k B) :
    u.toLinearMap.comp (taylor (transfer u r)) = (taylor r).comp (diagonal u.toLinearMap).toLinearMap := by
  apply HHBarMap.ext_word
  intro w
  cases w with
  | nil =>
    rw [LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,taylor_word,
      show diagonal u.toLinearMap (word []) = word [] from map_one _,taylor_word]
    exact map_zero _
  | cons a w =>
    simp only [LinearMap.comp_apply,taylor_word,transfer,AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

theorem transfer_commute (u : Letters k A ≃ₗ[k] Letters k B) (r : List B → Letters k B)
    (e : ∀ i j, j ∈ (u (Finsupp.single i 1)).support → h j = g i) :
    (insertionBar h r).comp (diagonal u.toLinearMap).toLinearMap =
      (diagonal u.toLinearMap).toLinearMap.comp (insertionBar g (transfer u r)) := by
  rw [← diagonal_expand]
  apply (corestrict_defect_iff _ _ _ (strict_graded _ e) (insertion_odd _ _) (insertion_odd _ _)).mp
  rw [defect,diagonal_expand,LinearMap.comp_sub,← LinearMap.comp_assoc,
    corestrict_insertion,← LinearMap.comp_assoc,corestrict_diagonal,
    LinearMap.comp_assoc,corestrict_insertion,transfer_eval,sub_self]

theorem conjugate_eq (u : Letters k A ≃ₗ[k] Letters k B) (r : List B → Letters k B)
    (e : ∀ i j, j ∈ (u (Finsupp.single i 1)).support → h j = g i) :
    conjugate u (insertionBar h r) = insertionBar g (transfer u r) := by
  have eq : (insertionBar h r).comp (diagonalIso u).toLinearMap =
      (diagonalIso u).toLinearMap.comp (insertionBar g (transfer u r)) := transfer_commute u r e
  rw [conjugate,eq]
  apply LinearMap.ext
  intro z
  simp

#print axioms diagonal_expand
#print axioms conjugate_eq
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
