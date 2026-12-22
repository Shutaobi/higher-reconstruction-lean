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


section ExactCore
variable {C₀ J₀ Q₀ : Type u} [Ring C₀] [Algebra k C₀] [Ring Q₀] [Algebra k Q₀]
  {U₀ : HHBarMap.Model k J₀ C₀} {P₀ : DGSide U₀ Q₀}

private theorem nativeTransferBinary (T : NCCR.Transfer P₀)
    (a b : T.J) (ha : T.M.g a = -1) (hb : T.M.g b = -1) :
    T.M.m [a,b] =
      -((LinearEquiv.ofBijective T.M.zeroCoordinates T.coords).symm
        (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val := by
  let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
  let p : T.M.zeroLetters := ⟨T.M.m [a,b], (T.M.mem_zeroLetters _).mpr (by
    intro j hj
    exact (T.M.grade [a,b] (by simp) j hj).trans (by simp [degree,ha,hb]))⟩
  let x := T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1)
  have hp : E p = -x := T.M.projPair a b ha hb
  have hh : p = E.symm (-x) := E.injective (hp.trans (E.apply_symm_apply (-x)).symm)
  have hn : E.symm (-x) = -(E.symm x) := map_neg E.symm x
  exact congrArg (fun z : T.M.zeroLetters => z.val) (hh.trans hn)

private theorem nativeTransferTaylor₂ (T : NCCR.Transfer P₀)
    (a b : T.J) (ha : T.M.g a = -1) (hb : T.M.g b = -1) :
    let F := P₀.taylorQ T.t
    let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
    P₀.dQ (-(F (word [a,b]))) =
      F (word [a]) * F (word [b]) -
        F (letter ((E.symm
          (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val)) := by
  let F := P₀.taylorQ T.t
  let E := LinearEquiv.ofBijective T.M.zeroCoordinates T.coords
  let x := (E.symm (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val
  let p := F (word [a]) * F (word [b])
  change P₀.dQ (-(F (word [a,b]))) = p - F (letter x)
  have sites : insertionSites [a,b] =
      [([],[a],[b]),([],[a,b],[]),([a],[b],[])] := rfl
  have e : T.M.b (word [a,b]) = letter (T.M.m [a,b]) := by
    rw [Model.b,insertionBar_word,sites]
    simp [insertAt,T.m,degree,word_nil,koszulSign]
  have q : DGSide.quadratic T.M.g F (word [a,b]) = -p := by
    rw [DGSide.quadratic_word]
    have h0 : F (word []) = 0 := (COS.taylor P₀ T.t).empty
    simp [splits,h0,degree,ha,p,koszulSign]
  have h : F (T.M.b (word [a,b])) =
      -(P₀.dQ (F (word [a,b]))) + DGSide.quadratic T.M.g F (word [a,b]) :=
    LinearMap.congr_fun (COS.taylor P₀ T.t).chain (word [a,b])
  have hm : T.M.m [a,b] = -x := nativeTransferBinary T a b ha hb
  have hs : F (T.M.b (word [a,b])) = -(F (letter x)) :=
    (congrArg F e).trans ((congrArg (fun z => F (letter z)) hm).trans
      ((congrArg F (map_neg letter x)).trans (map_neg F (letter x))))
  have h' : -(F (letter x)) = -(P₀.dQ (F (word [a,b]))) + -p :=
    hs.symm.trans (h.trans (congrArg (fun z => -(P₀.dQ (F (word [a,b]))) + z) q))
  calc
    P₀.dQ (-(F (word [a,b]))) = -(P₀.dQ (F (word [a,b]))) := map_neg _ _
    _ = (-(P₀.dQ (F (word [a,b]))) + -p) + p := by
      rw [add_assoc,neg_add_cancel,add_zero]
    _ = p - F (letter x) := by rw [← h',sub_eq_add_neg,add_comm]
end ExactCore

/-- The suspended binary operation is negative multiplication, in the
exact selected transfer's chosen H⁰ coordinates. -/
theorem actual_m₂_coordinates (i : A.Unmarked G)
    (a b : i.transfer.J) (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) :
    i.transfer.M.m [a,b] =
      -((LinearEquiv.ofBijective i.transfer.M.zeroCoordinates i.transfer.coords).symm
        (i.transfer.M.proj (Finsupp.single a 1) *
          i.transfer.M.proj (Finsupp.single b 1))).val :=
  letI := A.active
  nativeTransferBinary i.transfer a b ha hb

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
          (T.M.proj (Finsupp.single a 1) * T.M.proj (Finsupp.single b 1))).val)) :=
  letI := A.active
  nativeTransferTaylor₂ i.transfer a b ha hb

#print axioms actual_m₂_coordinates
#print axioms actual_binary_taylor
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
