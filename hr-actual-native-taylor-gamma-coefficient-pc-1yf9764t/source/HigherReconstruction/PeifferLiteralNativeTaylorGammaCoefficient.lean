import HigherReconstruction.PeifferLiteralNativeTaylorGammaJoin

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










/-- The same suspended basis output has a concrete old word-cycle representative;
its coefficient is read by the selected full H⁻¹ chart, not a new sign oracle. -/
theorem actual_native_raw_gamma_coefficient (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    let g := gamma (balanced W).act t.σ (fun p q => t.v p q) x y z
    ∃ u : W.words.fragment.Z,
      W.in1 u.val = F (letter (T.M.m [a,b,c])) ∧
      (W.words.fragment.projectCycles u).val = g ∧
      ((i.read.coefficient t).cycle t).val x y z =
        i.read.e (COS.cls (full W) (-1) (BarRead.word W u)) := by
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
  let v := COS.unaryLift (COS.taylor P T.t) T.m (-2) m
  have hv : v.val = F (letter (T.M.m [a,b,c])) := rfl
  have hv1 : v.val ∈ W.piece 1 := by
    have h : v.val ∈ P.weight ((-2 : ℤ) + 1) := v.property.1
    change v.val ∈ P.weight (-1) at h
    rw [(basis W).weight_eq (augmentation W) (-1), W.signed_nonpos (by decide : (-1 : ℤ) ≤ 0)] at h
    exact h
  have hvd : W.d v.val = 0 := by
    have h : P.dQ v.val = 0 := v.property.2
    rw [(basis W).dQ_eq (augmentation W)] at h
    exact h
  let q : W.piece 1 := ⟨v.val,hv1⟩
  have hqin : W.in1 (W.out1 q.val) = q.val := by
    have h := congrArg Subtype.val (W.degree1.apply_symm_apply q)
    change W.in1 (W.degree1.symm q) = q.val at h
    rw [W.degree1_inv] at h
    exact h
  let u : W.words.fragment.Z := ⟨W.out1 q.val, by
    have h : W.i (W.words.d₁ (W.out1 q.val)) = 0 := by
      rw [← W.d_in1, hqin]
      exact hvd
    have h' := congrArg W.out0 h
    rw [W.out0_i,map_zero] at h'
    exact h'⟩
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  let t := actualPeifferTaylorChoice i
  let g := gamma (balanced W).act t.σ (fun p q => t.v p q) x y z
  have hug : (W.words.fragment.projectCycles u).val = g := by
    change actualBalancedRead W q.val = _
    rw [show q.val = F (letter (T.M.m [a,b,c])) from hv]
    exact actual_native_raw_m₃_gamma i a b c ha hb hc
  refine ⟨u,hqin.trans hv,hug,?_⟩
  have hk : (⟨g,((balanced W).representative t t).property.1 x y z⟩ :
      LinearMap.ker (balanced W).bd) = W.words.fragment.projectCycles u :=
    Subtype.ext hug.symm
  calc
    ((i.read.coefficient t).cycle t).val x y z =
        (i.read.coefficient t).e ⟨g,((balanced W).representative t t).property.1 x y z⟩ :=
      (i.read.coefficient t).cycle_formula t x y z
    _ = i.read.e (BarRead.negative W (W.words.fragment.projectCycles u)) :=
      congrArg (i.read.coefficient t).e hk
    _ = i.read.e (COS.cls (full W) (-1) (BarRead.word W u)) :=
      congrArg i.read.e (BarRead.negative_mk W u)

#print axioms actual_native_raw_gamma_coefficient
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
