import HigherReconstruction.PeifferLiteralFixedPhiNativeWindow

/-! Exact binary Taylor defect on the actual selected transfer. -/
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

/-- The suspended binary operation is negative multiplication, in the
exact selected transfer's chosen H⁰ coordinates. -/
theorem actual_m₂_coordinates (i : A.Unmarked G)
    (a b : i.transfer.J) (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) :
    i.transfer.M.m [a,b] =
      -((LinearEquiv.ofBijective i.transfer.M.zeroCoordinates i.transfer.coords).symm
        (i.transfer.M.proj (Finsupp.single a 1) *
          i.transfer.M.proj (Finsupp.single b 1))).val := by
  letI := A.active
  let T := i.transfer
  let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
  let p : T.M.zeroLetters := ⟨T.M.m [a,b], (T.M.mem_zeroLetters _).mpr (by
    intro j hj
    have h := T.M.grade [a,b] (by simp) j hj
    simpa [degree,ha,hb] using h)⟩
  let x := T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1)
  have hp : E p = -x := T.M.projPair a b ha hb
  have hh : p = -(E.symm x) := by
    apply E.injective
    rw [hp,map_neg,E.apply_symm_apply]
  exact congrArg Subtype.val hh

/-- First two coefficients of the original Taylor morphism to the
h-adjoined Q, not coefficients of a substitute two-term source. -/
theorem actual_binary_taylor (i : A.Unmarked G)
    (a b : i.transfer.J) (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) :
    letI := A.active
    let T := i.transfer
    let P := presentation W₁
    let F := P.taylorQ T.t
    let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
    P.dQ (-(F (word [a,b]))) =
      F (word [a]) * F (word [b]) -
        F (letter ((E.symm
          (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val)) := by
  letI := A.active
  let T := i.transfer
  let P := presentation W₁
  let F := P.taylorQ T.t
  let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
  change P.dQ (-(F (word [a,b]))) = F (word [a]) * F (word [b]) -
    F (letter ((E.symm (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val))
  have sites : insertionSites [a,b] =
      [([],[a],[b]),([],[a,b],[]),([a],[b],[])] := rfl
  have e : T.M.b (word [a,b]) = letter (T.M.m [a,b]) := by
    rw [Model.b,insertionBar_word,sites]
    simp [insertAt,T.m,degree,word_nil,koszulSign]
  have q : DGSide.quadratic T.M.g F (word [a,b]) = -(F (word [a]) * F (word [b])) := by
    rw [DGSide.quadratic_word]
    have h0 : F (word []) = 0 := (COS.taylor P T.t).empty
    simp [splits,h0,degree,ha,koszulSign]
  have h := LinearMap.congr_fun (COS.taylor P T.t).chain (word [a,b])
  change F (T.M.b (word [a,b])) =
    -(P.dQ (F (word [a,b]))) + DGSide.quadratic T.M.g F (word [a,b]) at h
  rw [e,q,actual_m₂_coordinates i a b ha hb,map_neg,map_neg] at h
  rw [map_neg]
  change -(F (letter ((E.symm (T.M.proj (Finsupp.single a 1) *
    T.M.proj (Finsupp.single b 1))).val))) =
    -(P.dQ (F (word [a,b]))) + -(F (word [a]) * F (word [b])) at h
  calc
    -(P.dQ (F (word [a,b]))) =
        (-(P.dQ (F (word [a,b]))) + -(F (word [a]) * F (word [b]))) +
          (F (word [a]) * F (word [b])) := by
      rw [add_assoc,neg_add_cancel,add_zero]
    _ = _ := by rw [← h,sub_eq_add_neg,add_comm]

#print axioms actual_m₂_coordinates
#print axioms actual_binary_taylor
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
