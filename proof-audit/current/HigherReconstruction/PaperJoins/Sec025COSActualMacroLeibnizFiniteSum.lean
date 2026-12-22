import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeParityInduction21

/-! The true raw differential on a whole product. Every occurrence is indexed
by its original prefix, even when two of the original blocks are equal. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

theorem originalCOS_rawCobar_macroWordAllSites21 {k : Type} [Field k] {J : ℤ → Type}
    (m : Ops k (Sigma J)) (p : List (NonemptyBlock21 J)) :
    let prodB := fun bs : List (NonemptyBlock21 J) => (bs.map (bareBlock21 k)).prod
    rawCobDifferential21 m (prodB p) =
      ((splits p).map (fun z => match z.2 with
        | [] => 0
        | b :: t => rawCobParity21 k J (prodB z.1) *
            bareCobBlockDifferential21 m b.val * prodB t)).sum := by
  let prodB := fun bs : List (NonemptyBlock21 J) => (bs.map (bareBlock21 k)).prod
  let site := fun z : List (NonemptyBlock21 J) × List (NonemptyBlock21 J) =>
    match z.2 with
    | [] => (0 : RawBlockAlgebra21 k J)
    | b :: t => rawCobParity21 k J (prodB z.1) * bareCobBlockDifferential21 m b.val * prodB t
  change rawCobDifferential21 m (prodB p) = ((splits p).map site).sum
  have atTail (b : NonemptyBlock21 J) (z : List (NonemptyBlock21 J) × List (NonemptyBlock21 J)) :
      site (b :: z.1,z.2) = rawCobParity21 k J (bareBlock21 k b) * site z := by
    obtain ⟨l,r⟩ := z
    cases r with
    | nil => exact (mul_zero _).symm
    | cons c t =>
      change rawCobParity21 k J (bareBlock21 k b * prodB l) *
          bareCobBlockDifferential21 m c.val * prodB t =
        rawCobParity21 k J (bareBlock21 k b) *
          (rawCobParity21 k J (prodB l) * bareCobBlockDifferential21 m c.val * prodB t)
      simp only [map_mul,mul_assoc]
  have tails (b : NonemptyBlock21 J)
      (xs : List (List (NonemptyBlock21 J) × List (NonemptyBlock21 J))) :
      (((xs.map (fun z => (b :: z.1,z.2))).map site).sum) =
        rawCobParity21 k J (bareBlock21 k b) * (xs.map site).sum := by
    induction xs with
    | nil => exact (mul_zero _).symm
    | cons z zs ih =>
      change site (b :: z.1,z.2) + (((zs.map (fun y => (b :: y.1,y.2))).map site).sum) =
        rawCobParity21 k J (bareBlock21 k b) * (site z + (zs.map site).sum)
      rw [atTail,ih,mul_add]
  induction p with
  | nil =>
    change rawCobDifferential21 m 1 = 0 + 0
    simpa only [add_zero] using (rawCobDifferential_one21 m)
  | cons b bs ih =>
    change rawCobDifferential21 m (bareBlock21 k b * prodB bs) =
      site ([],b :: bs) + ((((splits bs).map (fun z => (b :: z.1,z.2))).map site).sum)
    have head : site ([],b :: bs) = bareCobBlockDifferential21 m b.val * prodB bs := by
      change rawCobParity21 k J (1 : RawBlockAlgebra21 k J) *
        bareCobBlockDifferential21 m b.val * prodB bs = _
      rw [map_one,one_mul]
    rw [rawCobDifferential_leibniz21,rawCobDifferential_block21,ih,head,tails]

#print axioms originalCOS_rawCobar_macroWordAllSites21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
