import HigherReconstruction.HRFormsMCModel

/-! Install the frozen Hochschild side on its actual quotient towers.
Only the two already present fixed/odd choices are new instances of these
form operations; the even structure is the installed one, definitionally
up to proof irrelevance for the lowering and square-law proofs. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart

section
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

abbrev originalHochSideTower31 (P : Palette k I) (j : Side) (W : ℕ) (p : ℤ) : Tower k where
  G m := Trunc P j (W:ℤ) p m
  down _ _ h := Submodule.factor (layer_mono P (j:=j) (M:=(W:ℤ)) (p:=p) h)

variable [CharZero k]

def originalHochSideOps31 (P : Palette k I) (j : Side) (W : ℕ) : Ops k where
  D := originalHochSideTower31 P j W
  δ p m := IntervalQuotient.d P j (W:ℤ) (p+1) m
  lowerD := by
    intro p a b h x
    obtain ⟨u,rfl⟩ := (layer P j (W:ℤ) (p+1) b).mkQ_surjective x
    rfl
  square := by
    intro p m x
    obtain ⟨u,rfl⟩ := (layer P j (W:ℤ) (p+1) m).mkQ_surjective x
    have h : IntervalQuotient.D P j (W:ℤ) (p+1+1)
        (IntervalQuotient.D P j (W:ℤ) (p+1) u) = 0 :=
      Subtype.ext (tail_square P u.property)
    change IntervalQuotient.cut P j (W:ℤ) (p+1+1+1) m
        (IntervalQuotient.D P j (W:ℤ) (p+1+1)
          (IntervalQuotient.D P j (W:ℤ) (p+1) u)) = 0
    rw [h,map_zero]
  B p q m := Weight.χ k p • IntervalQuotient.b P j (W:ℤ) (p+1) (q+1) m
  lowerB := by
    intro p q a b h x y
    obtain ⟨u,rfl⟩ := (layer P j (W:ℤ) (p+1) b).mkQ_surjective x
    obtain ⟨v,rfl⟩ := (layer P j (W:ℤ) (q+1) b).mkQ_surjective y
    simp only [LinearMap.smul_apply,map_smul]
    rfl

theorem originalHochSideOps_even31 (P : Palette k I) (W : ℕ) :
    originalHochSideOps31 P .even W = hochOps P W := rfl

end

#print axioms originalHochSideTower31
#print axioms originalHochSideOps31
#print axioms originalHochSideOps_even31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
