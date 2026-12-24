import HigherReconstruction.HRFormsMCModel
import HigherReconstruction.PaperJoins.Sec031ActualNativeStrictTruncatedFormsNaturality

/-! The very same completed polynomial-form operations as HRForms.hochOps,
now on the fixed, odd as well as even ORIGINAL tail quotients. No new
model, differential, bracket or scalar action is chosen. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]

abbrev actualSideTower31 (P : Palette k I) (a : Side) (M d : ℤ) : Tower k where
  G m := Trunc P a M d m
  down _ _ h := Submodule.factor (layer_mono P (j:=a) (M:=M) (p:=d) h)

def actualSideOps31 (P : Palette k I) (a : Side) (M : ℤ) : Ops k where
  D := actualSideTower31 P a M
  δ p m := IntervalQuotient.d P a M (p+1) m
  lowerD := by
    intro p i j h x
    obtain ⟨u,rfl⟩ := (layer P a M (p+1) j).mkQ_surjective x
    rfl
  square := by
    intro p m x
    obtain ⟨u,rfl⟩ := (layer P a M (p+1) m).mkQ_surjective x
    have h : IntervalQuotient.D P a M (p+1+1)
      (IntervalQuotient.D P a M (p+1) u) = 0 := Subtype.ext (tail_square P u.property)
    change IntervalQuotient.cut P a M (p+1+1+1) m
      (IntervalQuotient.D P a M (p+1+1)
        (IntervalQuotient.D P a M (p+1) u)) = 0
    rw [h,map_zero]
  B p q m := Weight.χ k p • IntervalQuotient.b P a M (p+1) (q+1) m
  lowerB := by
    intro p q i j h x y
    obtain ⟨u,rfl⟩ := (layer P a M (p+1) j).mkQ_surjective x
    obtain ⟨v,rfl⟩ := (layer P a M (q+1) j).mkQ_surjective y
    simp only [LinearMap.smul_apply,map_smul]
    rfl

/-- Literally the previously verified even simplicial model, not a
second choice of Ω or an isomorphic different dg object. -/
theorem actualSideOps_even31 (P : Palette k I) (W : ℕ) :
    actualSideOps31 P .even (W:ℤ) = hochOps P W := rfl

def actualSideMC31 (P : Palette k I) (a : Side) (M : ℤ) : DR.Simplicial.SetData :=
  locus (actualSideOps31 P a M)

theorem actualSideMC_even31 (P : Palette k I) (W : ℕ) :
    actualSideMC31 P .even (W:ℤ) = hochMC P W := rfl

#print axioms actualSideOps31
#print axioms actualSideOps_even31
#print axioms actualSideMC_even31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
