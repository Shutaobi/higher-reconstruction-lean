import HigherReconstruction.PeifferLiteralNativeTaylorTernary

/-! Exact original boundary quotient of Taylor coefficients on the actual selected transfer. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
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



/-- The degree -2 Taylor coefficient supplies the actual boundary
killed in the balanced degree -1 quotient. -/
theorem actual_taylor_F₃_boundary (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let P := presentation W
    ∃ v : W.piece 2, v.val = P.taylorQ i.transfer.t (word [a,b,c]) ∧
      W.balancedEquiv.symm (W.actual.π (W.down 1 v)) = 0 := by
  letI := A.active
  let W := W₁
  let P := presentation W
  let T := i.transfer
  have hd : degree T.M.g [a,b,c] + 1 = (-2 : ℤ) := by
    change T.M.g a = -1 at ha
    change T.M.g b = -1 at hb
    change T.M.g c = -1 at hc
    simp [degree,ha,hb,hc]
  have hv := (COS.taylor P T.t).grade [a,b,c]
  rw [hd,(basis W).weight_eq (augmentation W) (-2)] at hv
  change P.taylorQ T.t (word [a,b,c]) ∈ W.signedPiece (-2) at hv
  rw [W.signed_nonpos (by decide : (-2 : ℤ) ≤ 0)] at hv
  let v : W.piece 2 := ⟨_,hv⟩
  have h : W.actual.π (W.down 1 v) = 0 := W.actual.π_d₂ v
  exact ⟨v,rfl,(congrArg W.balancedEquiv.symm h).trans (map_zero _)⟩

/-- The literal −F₂ coefficient descends to the balanced quotient and
has the multiplication defect of the exact unary section, on basis
inputs. This does not assert a relation on separately chosen lifts. -/
theorem actual_taylor_F₂_defect (i : A.Unmarked G) (a b : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F := (presentation W).taylorQ T.t
    let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
    let x := (E.symm (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val
    ∃ v : W.piece 1, v.val = -(F (word [a,b])) ∧
      (W.evenIso (W.words.bd (W.balancedEquiv.symm (W.actual.π v)))).val =
        F (word [a]) * F (word [b]) - F (letter x) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let P := presentation W
  let F := P.taylorQ T.t
  have hd : degree T.M.g [a,b] + 1 = (-1 : ℤ) := by
    change T.M.g a = -1 at ha
    change T.M.g b = -1 at hb
    simp [degree,ha,hb]
  have hv := (COS.taylor P T.t).grade [a,b]
  rw [hd,(basis W).weight_eq (augmentation W) (-1)] at hv
  change F (word [a,b]) ∈ W.signedPiece (-1) at hv
  rw [W.signed_nonpos (by decide : (-1 : ℤ) ≤ 0)] at hv
  let v : W.piece 1 := ⟨-(F (word [a,b])),Submodule.neg_mem _ hv⟩
  have bdx : W.evenIso (W.words.bd (W.balancedEquiv.symm (W.actual.π v))) =
      W.actualD₁ v :=
    (W.balancedEquiv_bd _).symm.trans
      ((congrArg W.actual.bd (W.balancedEquiv.apply_symm_apply _)).trans (W.actual.bd_π v))
  have h := congrArg Subtype.val bdx
  change (W.evenIso (W.words.bd (W.balancedEquiv.symm (W.actual.π v)))).val = W.d v.val at h
  have deq : P.dQ = W.d := (basis W).dQ_eq (augmentation W)
  have hdv : W.d v.val = P.dQ (-(F (word [a,b]))) :=
    (LinearMap.congr_fun deq (-(F (word [a,b])))).symm
  exact ⟨v,rfl,h.trans (hdv.trans (actual_binary_taylor i a b ha hb))⟩

/-- Normalization uses the designated unit of the same strict transfer. -/
theorem actual_taylor_F₂_unit (i : A.Unmarked G) (a : i.transfer.J) :
    letI := A.active
    let T := i.transfer
    let F := (presentation W₁).taylorQ T.t
    F (word [T.M.u,a]) = 0 ∧ F (word [a,T.M.u]) = 0 := by
  letI := A.active
  let T := i.transfer
  have h := COS.taylor (presentation W₁) T.t
  exact ⟨h.strict [T.M.u,a] (by simp) (by exact le_rfl),
    h.strict [a,T.M.u] (by simp) (by exact le_rfl)⟩

#print axioms actual_taylor_F₂_unit
#print axioms actual_taylor_F₃_boundary
#print axioms actual_taylor_F₂_defect
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
