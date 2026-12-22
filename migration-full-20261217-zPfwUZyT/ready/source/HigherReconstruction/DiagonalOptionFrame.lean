import HigherReconstruction.DiagonalOptionSplit
import HigherReconstruction.DiagonalExteriorTransport
import HigherReconstruction.DiagonalResidueOperator

/-!
# An adapted homogeneous frame of Δ

The two rows have weights a and a+1. This accounts for the cone shift
when the reduced differential uses contraction at the period axis.
-/

namespace HigherReconstruction.DiagonalExterior
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis
open DiagonalWeights DiagonalMixed CompletedDiagonalFormal DiagonalPhi DiagonalRect

variable {A I : Type*} [CommRing A] [Fintype I]

omit [Fintype I] in
theorem delete_const : Constant (deleteMap (Periodic A) I) :=
  fun _ hx i => hx (some i)

omit [Fintype I] in
theorem include_const : Constant (includeMap (Periodic A) I) := by
  intro x hx i
  cases i with
  | none => exact Mono.zero _
  | some i => exact hx i

omit [Fintype I] in
theorem front_const (i : Option I) : Mono 0 (front (Periodic A) I i) := by
  cases i with
  | none => exact Mono.one
  | some i => exact Mono.zero _

theorem split_grade (n : ℤ) (x : Big (Periodic A) I) :
    x ∈ extVec A (Option I) n ↔
      (together (Periodic A) I x).1 ∈ extVec A I n ∧
      (together (Periodic A) I x).2 ∈ extVec A I (n+1) := by
  constructor
  · intro hx
    rw [old_row,new_row]
    have hc : wt 1 (contract (LinearMap.proj none) : End A (Option I)) := by
      have h : wt 1 (factorization (LinearMap.proj none) (0 : W A (Option I))) :=
        factorization_pi _ _ (fun _ hy => hy none) (fun _ => Mono.zero _)
      rwa [factorization,map_zero,add_zero] at h
    exact ⟨pi_to_pi _ delete_const n _ hx,
      pi_to_pi _ delete_const _ _ (degree_on_vectors _ _ hc n x hx)⟩
  · rintro ⟨hl,hr⟩
    have h1 := pi_to_pi _ include_const _ _ hl
    have h2 := pi_to_pi _ include_const _ _ hr
    have h3 := degree_on_vectors _ _ (wedge_wt _ front_const) _ _ h2
    rw [show n+1+(-1)=n by omega] at h3
    have he : x = (together (Periodic A) I).symm
        ((together (Periodic A) I x).1,(together (Periodic A) I x).2) :=
      ((together (Periodic A) I).symm_apply_apply _).symm
    rw [he,join]
    exact Submodule.add_mem _ h1 h3

abbrev Leg (I : Type*) [Fintype I] := Idx (Fintype.card I)
abbrev len (I : Type*) [Fintype I] := weight (Fintype.card I)
def pairedBasis (R I : Type*) [CommRing R] [Fintype I] :
    Module.Basis (Leg I ⊕ Leg I) R (Big R I) :=
  ((exteriorPiBasis R I).prod (exteriorPiBasis R I)).map (together R I).symm

theorem paired_left {R : Type*} [CommRing R] (x : Big R I) (j : Leg I) :
    (pairedBasis R I).repr x (Sum.inl j) =
      (exteriorPiBasis R I).repr (together R I x).1 j := by
  rw [pairedBasis,Module.Basis.map_repr,LinearEquiv.trans_apply,Module.Basis.prod_repr_inl]
  rfl

theorem paired_right {R : Type*} [CommRing R] (x : Big R I) (j : Leg I) :
    (pairedBasis R I).repr x (Sum.inr j) =
      (exteriorPiBasis R I).repr (together R I x).2 j := by
  rw [pairedBasis,Module.Basis.map_repr,LinearEquiv.trans_apply,Module.Basis.prod_repr_inr]
  rfl

variable {k : Type*} [Field k] [CharZero k] (F : MvPowerSeries I (Periodic k))

def adapted : Frame (diagonal F) where
  idx := Leg I ⊕ Leg I
  b := pairedBasis _ _
  w := Sum.elim (len I) (fun j => len I j+1)
  grade n := by
    apply Submodule.ext
    intro x
    rw [show (diagonal F).part n = extVec (Coeff k I) (Option I) n by rfl,split_grade]
    constructor
    · rintro ⟨hl,hr⟩ (i|i)
      · rw [paired_left]; exact hl i
      · rw [paired_right]
        change Mono (n+(len I i+1)) _
        rw [show n+(len I i+1)=n+1+len I i by omega]
        exact hr i
    · intro hx
      constructor
      · intro i
        rw [← paired_left]
        exact hx (Sum.inl i)
      · intro i
        rw [← paired_right]
        change Mono (n+1+len I i) _
        rw [show n+1+len I i=n+(len I i+1) by omega]
        exact hx (Sum.inr i)

#print axioms split_grade
#print axioms adapted
end
end HigherReconstruction.DiagonalExterior
