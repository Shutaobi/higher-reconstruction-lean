import HigherReconstruction.XZBarQuotient
import HigherReconstruction.XZBarCupEnds

/-!
# Restriction is multiplicative on the actual normalized bar quotient

The product uses the deconcatenation cup on representatives. Equality
for arbitrary representative choices is proved on the quotient.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000

def cupCycle (f g : Cycles k) : Cycles k :=
  represent (barCup f.val g.val) (cup_normal f.property.1 g.property.1)
    (cup_closed (cycles_closed f) (cycles_closed g))

def seriesCycle (z : PowerSeries k × PowerSeries k) : Cycles k :=
  represent (seriesBar z.1 z.2) (seriesBar_cycle z.1 z.2).1 (seriesBar_cycle z.1 z.2).2.2

theorem barClass_series (z : PowerSeries k × PowerSeries k) :
    barEquiv k (barClass (seriesCycle z)) = z := read_seriesBar _ _

def chooseCycle (c : BarH0 k) : Cycles k := seriesCycle (barEquiv k c)
theorem class_choose (c : BarH0 k) : barClass (chooseCycle c) = c := by
  apply (barEquiv k).injective; exact barClass_series _

def cup (f g : BarH0 k) : BarH0 k := barClass (cupCycle (chooseCycle f) (chooseCycle g))

theorem cup_class (f g : Cycles k) :
    cup (barClass f) (barClass g) = barClass (cupCycle f g) := by
  apply (barEquiv k).injective
  have hf : readBar (chooseCycle (barClass f)).val = readBar f.val := by
    rw [← barEquiv_mk,class_choose,barEquiv_mk]
  have hg : readBar (chooseCycle (barClass g)).val = readBar g.val := by
    rw [← barEquiv_mk,class_choose,barEquiv_mk]
  rw [cup,barEquiv_mk,barEquiv_mk]
  change readBar (barCup _ _) = readBar (barCup _ _)
  rw [barCup_read,barCup_read,hf,hg]

theorem quotient_cup_yoneda (f g : BarH0 k) :
    barToAbsolute k (cup f g) = yoneda (barToAbsolute k f) (barToAbsolute k g) := by
  apply (absRepresentatives k).injective
  have h (x : BarH0 k) : restrict (chooseCycle x).val =
      absRepresentatives k (barToAbsolute k x) :=
    (comparison_on_representatives (chooseCycle x)).symm.trans
      (congrArg (fun w : BarH0 k => absRepresentatives k (barToAbsolute k w)) (class_choose x))
  exact (comparison_on_representatives (cupCycle (chooseCycle f) (chooseCycle g))).trans
    ((barCup_yoneda (chooseCycle f).val (chooseCycle g).val).trans
      ((congrArg₂ cochainProduct (h f) (h g)).trans
        (yoneda_rep (barToAbsolute k f) (barToAbsolute k g)).symm))

def barDual (k : Type u) [Field k] : BarH0 k ≃ₗ[k] Dual k :=
  (barToAbsolute k).trans (dualEquiv k)

theorem barDual_mul (f g : BarH0 k) :
    barDual k (cup f g) = barDual k f * barDual k g := by
  simp only [barDual,LinearEquiv.trans_apply,quotient_cup_yoneda,dual_product]

theorem barDual_series (z : PowerSeries k × PowerSeries k) :
    barDual k (barClass (seriesCycle z)) = asDual k z := by
  simp only [barDual,barToAbsolute,LinearEquiv.trans_apply,dualEquiv_apply,
    LinearEquiv.apply_symm_apply,barClass_series]

#print axioms cup_class
#print axioms quotient_cup_yoneda
#print axioms barDual_mul
#print axioms barDual_series
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
