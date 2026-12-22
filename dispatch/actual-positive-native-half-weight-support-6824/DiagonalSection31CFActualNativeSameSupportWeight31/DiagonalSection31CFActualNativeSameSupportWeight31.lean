import HigherReconstruction.OddRoofWeight

/-! On homogeneous supports, internal change is the suspended degree
plus the unit correction 1 minus the word length. Thus the ORIGINAL filtration weight
only remembers the exterior labels and that degree; it is unchanged
between the actual two Laurent period assignments. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

private theorem printedCFNativeInternalSum31 (P : Palette k I)
    (d : Bool) (w : List (P.S × ℤ)) :
    degree (internal P d) w = degree (wt d P.g) w + (w.length:ℤ) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change internal P d x + degree (internal P d) w =
      wt d P.g x + degree (wt d P.g) w + ((x::w).length:ℤ)
    rw [ih,internal,List.length_cons,Nat.cast_succ]
    omega

private theorem printedCFNativeChangeIntOfGrade31 (P : Palette k I) {d : Bool}
    {w : List (P.S × ℤ)} {y : P.S × ℤ} {p : ℤ}
    (h : wt d P.g y = degree (wt d P.g) w + p) :
    changeInt P d w y = p+1-(w.length:ℤ) := by
  rw [changeInt,printedCFNativeInternalSum31,internal,h]
  omega

theorem printedCFNativeSameSupportWeight31 (P : Palette k I) (M : ℤ)
    {d c : Bool} {w v : List (P.S × ℤ)} {x y : P.S × ℤ} {p : ℤ}
    (hword : w.map Prod.fst = v.map Prod.fst) (hout : x.1 = y.1)
    (hx : wt d P.g x = degree (wt d P.g) w + p)
    (hy : wt c P.g y = degree (wt c P.g) v + p) :
    weight P M d w x = weight P M c v y := by
  have hlen : w.length = v.length := by
    simpa only [List.length_map] using congrArg List.length hword
  have hgrade : changeInt P d w x = changeInt P c v y := by
    rw [printedCFNativeChangeIntOfGrade31 P hx,printedCFNativeChangeIntOfGrade31 P hy,hlen]
  have hdeg : degree (exterior P) w = degree (exterior P) v := by
    simpa only [degree,List.map_map,Function.comp_def,exterior] using
      congrArg (degree (fun a : P.S => (P.size a:ℤ))) hword
  have hext : changeExt P w x = changeExt P v y := by
    rw [changeExt,changeExt,hdeg]
    change (P.size x.1:ℤ) - degree (exterior P) v =
      (P.size y.1:ℤ) - degree (exterior P) v
    rw [hout]
  simp only [weight,hgrade,hext]

#print axioms printedCFNativeSameSupportWeight31
end HigherReconstruction.OddRoof.Taylor
