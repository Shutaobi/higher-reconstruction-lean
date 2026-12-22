import HigherReconstruction.DiagonalSection31DROriginalOddRelativePathCut31
import HigherReconstruction.DiagonalSection31DROriginalOddHalfSignCommonCut31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativeHalfCoalCommonCut31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativeStabilizer31

/-! Correct the actual adjusted odd gauge on the same original data.
For a given x, the period-conjugate half read first has a fixed value z;
enlarge the cut far enough to square the half power also on this z.
The corrected map is period fixed and coalgebra-compatible on x, and
intertwines the same two differentials at this same finite cut. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.BarLog
open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I)

theorem actualOddCorrectedGauge_sign_on_large_cut31 (f : Arrays P) (hf : GaugeData P f)
    (x : W P) :
    let s := actualOddPeriodFlip31 P
    let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    ∃ q : ℕ, ∀ r ≥ q,
      let G' := (expand f).comp (pathAt N r (2:k)⁻¹)
      s (G' (s x)) = G' x := by
  let s := actualOddPeriodFlip31 P
  let h := actualOddRelativeGauge31 P f hf
  let N : Module.End k (W P) := h.toLinearMap - 1
  let t : k := (2:k)⁻¹
  change ∃ q : ℕ, ∀ r ≥ q, s (expand f (pathAt N r t (s x))) = expand f (pathAt N r t x)
  have hOne : (1+N : Module.End k (W P)) = h.toLinearMap := by
    change 1 + (h.toLinearMap-1) = h.toLinearMap
    abel
  have s2 (y : W P) : s (s y) = y :=
    HigherReconstruction.Characteristic.Unfold.Smith.twice (chargeQ : E P → ℤ) y
  obtain ⟨q,hq⟩ := actualOddRelativeHalfSignCommonCut31 P f hf x
  let z : W P := s (pathAt N q t (s x))
  have small : ∀ i : ℕ, q < i → (N^i) (s x) = 0 := (hq q le_rfl).2.1
  have nil : LocallyNilpotent N := actualOddRelativeGaugeDeviationNilpotent31 P f hf
  obtain ⟨b,hb⟩ := nil z
  refine ⟨max q b, ?_⟩
  intro r hr
  have hqr : q ≤ r := (le_max_left _ _).trans hr
  have hbr : b ≤ r := (le_max_right _ _).trans hr
  have sameZ : s (pathAt N r t (s x)) = z :=
    congrArg s (actualOddRelativePathAt_extend31 P f hf q r hqr (s x) small t).symm
  have hback : pathAt N r t z = x := by
    rw [← sameZ]
    exact ((hq r hqr).2.2 t).2
  have hz (i : ℕ) (hi : r < i) : (N^i) z = 0 := hb i (lt_of_le_of_lt hbr hi)
  have hsq : pathAt N r t (pathAt N r t z) = h z :=
    (pathAt_half_same_bar_cut31 P N r z hz).trans
      (congrArg (fun D : Module.End k (W P) => D z) hOne)
  calc
    _ = expand f (h (s (pathAt N r t (s x)))) := by
      rw [actualOddExpandedRelativeGauge_read31 P f hf (s (pathAt N r t (s x))),s2]
    _ = expand f (h z) := congrArg (fun y : W P => expand f (h y)) sameZ
    _ = expand f (pathAt N r t (pathAt N r t z)) := congrArg (expand f) hsq.symm
    _ = _ := congrArg (fun y : W P => expand f (pathAt N r t y)) hback

namespace LinearRoof

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
variable {F : List (E P) → Letters k (E R)}
variable (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
variable (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

theorem actualSelectedOddCorrectedGauge_cut31 (x : W P) :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let V := Unary.Taylor.transfer (Unary.Taylor.linear P.oddFrame R.oddFrame L) (operations R Y true)
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    let D : Module.End k (W P) := (actualOddRelativeGauge31 P G hG).toLinearMap - 1
    let s := actualOddPeriodFlip31 P
    ∃ q : ℕ, ∀ r ≥ q,
      let G' := (expand G).comp (pathAt D r (2:k)⁻¹)
      (s (G' (s x)) = G' x) ∧
      (deconcat (G' x) = TensorProduct.map G' G' (deconcat x)) ∧
      G'.comp (insertionBar (gr P) (operations P N true)) =
        (insertionBar (gr P) V).comp G' := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P G hG).toLinearMap - 1
  let s := actualOddPeriodFlip31 P
  obtain ⟨p,hp⟩ := actualOddCorrectedGauge_sign_on_large_cut31 P G hG x
  obtain ⟨q,hq⟩ := actualOddRelativeHalfCoalCommonCut31 P G hG x
  refine ⟨max p q, ?_⟩
  intro r hr
  let C := pathAt D r (2:k)⁻¹
  let G' := (expand G).comp C
  have hsign : s (G' (s x)) = G' x := hp r ((le_max_left _ _).trans hr)
  have hC : deconcat (C x) = TensorProduct.map C C (deconcat x) :=
    (hq r ((le_max_right _ _).trans hr)).2.2 (2:k)⁻¹
  have hcoal : deconcat (G' x) = TensorProduct.map G' G' (deconcat x) := by
    have hg : Coal (expand G) := expand_is_coalgebra G
    calc
      _ = TensorProduct.map (expand G) (expand G) (deconcat (C x)) := hg.apply (C x)
      _ = TensorProduct.map (expand G) (expand G) (TensorProduct.map C C (deconcat x)) :=
        congrArg (TensorProduct.map (expand G) (expand G)) hC
      _ = _ := by
        change ((TensorProduct.map (expand G) (expand G)).comp (TensorProduct.map C C)) (deconcat x) =
          TensorProduct.map G' G' (deconcat x)
        rw [← TensorProduct.map_comp] <;> rfl
  refine ⟨hsign, hcoal, ?_⟩
  exact pathAt_preserves_odd_bar_endpoints31 P (adjustment P R N Y a strict).2 D
    (actualSelectedOddRelativeDeviationCommutes31 P R N Y a strict) r (2:k)⁻¹

#print axioms actualSelectedOddCorrectedGauge_cut31
end LinearRoof

#print axioms actualOddCorrectedGauge_sign_on_large_cut31
end HigherReconstruction.OddRoof.Taylor.Prism
end
