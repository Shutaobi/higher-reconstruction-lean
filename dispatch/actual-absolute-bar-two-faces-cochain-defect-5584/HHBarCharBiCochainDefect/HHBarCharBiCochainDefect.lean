import HigherReconstruction.HHBarCharBiCocycle

/-!
The first all-cochain comparison for the *same* two-sided algebraic bar.
The old `two_faces` for closed operators is insufficient to descend the
comparison to classes: the additional term below is exactly the core of
the Hochschild differential, with the one desuspension sign.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}

abbrev algebraicSymbol (z : Op k A) : Co k A := corestrict.comp z

theorem algebraicSymbol_grade {z : Op k A} (hz : Form g p z)
    {v : V k A} (hv : v ∈ Homogeneous k g q) :
    Grade g (q+p) (algebraicSymbol z v) :=
  from_word (hz.grade hv)

theorem algebraicSymbol_sign {z : Op k A} (hz : Form g p z) (w : V k A) :
    θ g 1 (algebraicSymbol z w) =
      koszulSign k (p+1) • algebraicSymbol z (parity g w) := by
  induction w using word_ind with
  | zero => simp
  | add u v h j => simp only [map_add,h,j,smul_add]
  | smul r w h => rw [map_smul,map_smul,h,map_smul,map_smul,smul_comm]
  | basis w =>
    rw [theta_grade _ (algebraicSymbol_grade hz (word_grade g w)),one_mul,parity_word,map_smul,
      smul_smul,← koszulSign_add,show degree g w+p+1 = p+1+degree g w by omega]

theorem algebraicSymbol_diff (D : RawDG k g) (p : ℤ) (z : Op k A) (w : V k A) :
    D.project (z w) =
      algebraicSymbol (D.bar.diff p z) w + koszulSign k p • algebraicSymbol z (D.b w) := by
  change corestrict (D.bar.b (z w)) =
    corestrict ((D.bar.diff p z) w) + koszulSign k p • corestrict (z (D.bar.b w))
  rw [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,map_sub,map_smul,sub_add_cancel]

theorem algebraicTwoFacesDefect (D : RawDG k g) {z : Op k A}
    (hz : Form g p z) (w : V k A) :
    D.d (algebraicSymbol z w) =
      koszulSign k (p+1) • algebraicSymbol z (D.b w) +
      koszulSign k (p+1) • conv D ((θ g (p+1)).comp corestrict) (algebraicSymbol z) w -
      conv D ((θ g 1).comp (algebraicSymbol z)) corestrict w -
      algebraicSymbol (D.bar.diff p z) w := by
  have e := algebraicSymbol_diff D p z w
  rw [project_formula,conv_relative D hz,charge,conv_scale,LinearMap.smul_apply] at e
  let a : L k A := conv D ((θ g (p+1)).comp corestrict) (algebraicSymbol z) w
  let b : L k A := conv D ((θ g 1).comp (algebraicSymbol z)) corestrict w
  let v : L k A := algebraicSymbol z (D.b w)
  let t : L k A := algebraicSymbol (D.bar.diff p z) w
  change -D.d (algebraicSymbol z w) - (b + koszulSign k p • a) =
    t + koszulSign k p • v at e
  change D.d (algebraicSymbol z w) =
    koszulSign k (p+1) • v + koszulSign k (p+1) • a - b - t
  calc
    _ = -(-D.d (algebraicSymbol z w) - (b + koszulSign k p • a)) -
        (b + koszulSign k p • a) := by abel
    _ = -(t + koszulSign k p • v) - (b + koszulSign k p • a) := by rw [e]
    _ = _ := by
      rw [← neg_sign,neg_smul,neg_smul]
      abel

#print axioms algebraicSymbol_grade
#print axioms algebraicSymbol_sign
#print axioms algebraicSymbol_diff
#print axioms algebraicTwoFacesDefect
#check algebraicTwoFacesDefect
end HigherReconstruction.Characteristic.DiagonalBar
