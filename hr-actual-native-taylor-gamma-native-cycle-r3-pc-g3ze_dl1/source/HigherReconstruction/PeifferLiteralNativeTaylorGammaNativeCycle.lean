import HigherReconstruction.PeifferLiteralNativeTaylorGammaVacuum

/-! Read the literal native ternary basis value through the original balanced kernel and selected coefficient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k










section CycleTyping
variable {Λ : Type u} [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

private def actualTaylorCyclePiece (v : _root_.HigherReconstruction.HHBarMap.DGSide.At.cycles (presentation W).weight (presentation W).dQ (-1)) :
    W.piece 1 := by
  have h : v.val ∈ (presentation W).weight (-1) ∧ (presentation W).dQ v.val = 0 :=
    v.property
  refine ⟨v.val,?_⟩
  have hp := h.1
  rw [(basis W).weight_eq (augmentation W) (-1)] at hp
  change v.val ∈ W.signedPiece (-1) at hp
  rw [W.signed_nonpos (by decide : (-1 : ℤ) ≤ 0)] at hp
  exact hp

private theorem actualTaylorCyclePiece_closed (v : _root_.HigherReconstruction.HHBarMap.DGSide.At.cycles (presentation W).weight (presentation W).dQ (-1)) :
    W.d (actualTaylorCyclePiece W v).val = 0 := by
  have h : v.val ∈ (presentation W).weight (-1) ∧ (presentation W).dQ v.val = 0 :=
    v.property
  change W.d v.val = 0
  exact (LinearMap.congr_fun ((basis W).dQ_eq (augmentation W)) v.val).symm.trans h.2
end CycleTyping

/-- Read the literal selected unary image of the ternary basis symbol as an
actual degree −1 cycle, before a separate coefficient comparison. -/
theorem actual_native_raw_basis_cycle (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F := (presentation W).taylorQ T.t
    ∃ q : W.piece 1, q.val = F (letter (T.M.m [a,b,c])) ∧ W.d q.val = 0 := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let P := presentation W
  let F := P.taylorQ T.t
  have hgrade : degree T.M.g [a,b,c] + 1 = (-2 : ℤ) := by
    change T.M.g a = -1 at ha
    change T.M.g b = -1 at hb
    change T.M.g c = -1 at hc
    simp [degree,ha,hb,hc]
  let m : Top k T.M.g (-2) := ⟨T.M.m [a,b,c], (Finsupp.mem_supported k _).mpr (by
    intro j hj
    have h := T.M.grade [a,b,c] (by simp) j hj
    exact h.trans hgrade)⟩
  let v : _root_.HigherReconstruction.HHBarMap.DGSide.At.cycles P.weight P.dQ (-1) := COS.unaryLift (COS.taylor P T.t) T.m (-2) m
  let q := actualTaylorCyclePiece W v
  have hv : q.val = F (letter (T.M.m [a,b,c])) := rfl
  exact ⟨q,hv,actualTaylorCyclePiece_closed W v⟩

#print axioms actual_native_raw_basis_cycle
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
