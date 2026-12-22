import HigherReconstruction.PeifferLiteralNativeTaylorBinary

/-! Exact ternary Taylor expansion on the actual selected transfer. -/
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


section ExactCore
variable {C₀ J₀ Q₀ : Type u} [Ring C₀] [Algebra k C₀] [Ring Q₀] [Algebra k Q₀]
  {U₀ : HHBarMap.Model k J₀ C₀} {P₀ : DGSide U₀ Q₀}

private theorem nativeTransferTaylor₃ (T : NCCR.Transfer P₀)
    (a b c : T.J) (ha : T.M.g a = -1) (hb : T.M.g b = -1)
    (x y : Letters k T.J) (xeq : T.M.m [a,b] = -x) (yeq : T.M.m [b,c] = -y) :
    let F := P₀.taylorQ T.t
    F (letter (T.M.m [a,b,c])) - F (letter x * word [c]) + F (word [a] * letter y) =
      -(P₀.dQ (F (word [a,b,c]))) - F (word [a]) * F (word [b,c]) + F (word [a,b]) * F (word [c]) := by
  let F := P₀.taylorQ T.t
  change F (letter (T.M.m [a,b,c])) - F (letter x * word [c]) + F (word [a] * letter y) =
    -(P₀.dQ (F (word [a,b,c]))) - F (word [a]) * F (word [b,c]) + F (word [a,b]) * F (word [c])
  have sites : insertionSites [a,b,c] =
      [([],[a],[b,c]),([],[a,b],[c]),([],[a,b,c],[]),
        ([a],[b],[c]),([a],[b,c],[]),([a,b],[c],[])] := rfl
  have e : T.M.b (word [a,b,c]) =
      -(letter x * word [c]) + letter (T.M.m [a,b,c]) + word [a] * letter y := by
    rw [HHBarMap.Model.b,insertionBar_word,sites]
    simp [insertAt,T.m,degree,word_nil,koszulSign,ha,xeq,yeq,add_assoc]
  have q : DGSide.quadratic T.M.g F (word [a,b,c]) =
      -(F (word [a]) * F (word [b,c])) + F (word [a,b]) * F (word [c]) := by
    have h0 : F (word []) = 0 := (COS.taylor P₀ T.t).empty
    rw [DGSide.quadratic_word]
    simp [splits,h0,degree,ha,hb,koszulSign]
  have h : F (T.M.b (word [a,b,c])) =
      -(P₀.dQ (F (word [a,b,c]))) + DGSide.quadratic T.M.g F (word [a,b,c]) :=
    LinearMap.congr_fun (COS.taylor P₀ T.t).chain (word [a,b,c])
  have h' := (congrArg F e).symm.trans
    (h.trans (congrArg (fun z => -(P₀.dQ (F (word [a,b,c]))) + z) q))
  simpa only [map_add,map_neg,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using h'
end ExactCore

/-- The actual ternary equation, before passage to the good-cut quotient.
The two inserted vectors use the very same H⁰ coordinates as the binary
calculation, and are extended as vectors, not as fresh basis indices. -/
theorem actual_ternary_taylor (i : A.Unmarked G)
    (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let T := i.transfer
    let P := presentation W₁
    let F := P.taylorQ T.t
    let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
    let x := (E.symm (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val
    let y := (E.symm (T.M.proj (Finsupp.single b 1) * T.M.proj (Finsupp.single c 1))).val
    F (letter (T.M.m [a,b,c])) - F (letter x * word [c]) + F (word [a] * letter y) =
      -(P.dQ (F (word [a,b,c]))) - F (word [a]) * F (word [b,c]) + F (word [a,b]) * F (word [c]) := by
  letI := A.active
  let T := i.transfer
  let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
  let x := (E.symm (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val
  let y := (E.symm (T.M.proj (Finsupp.single b 1) * T.M.proj (Finsupp.single c 1))).val
  exact nativeTransferTaylor₃ T a b c ha hb x y
    (actual_m₂_coordinates i a b ha hb) (actual_m₂_coordinates i b c hb hc)

#print axioms actual_ternary_taylor
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
