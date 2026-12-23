import HigherReconstruction.PaperJoins.Sec031CFOriginalPostMuGroundPeriod
import HigherReconstruction.HHAngularCFGersten

/-! The actual physical even component constructs one candidate Clifford PBW
table, not another choice of weights, of a Stokes row, or of a quasi-isomorphism.
The cut below computes the contribution of the *actual* ordinaryBrace sign
for arbitrary lists, including an empty middle and arbitrary integer periods. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular
open HigherReconstruction.Characteristic HigherReconstruction.Characteristic.Unfold
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators

private def doubleLabel {S : Type} (x : S × ℤ) : S × ℤ := (x.1,2*x.2)
private def halfLabel {S : Type} (x : S × ℤ) : S × ℤ := (x.1,x.2/2)
private theorem halfDouble_word31 {S : Type} (w : List (S × ℤ)) :
    (w.map doubleLabel).map halfLabel = w := by
  have h (v : S × ℤ) : halfLabel (doubleLabel v) = v := by
    rcases v with ⟨z,r⟩
    change (z,2*r/2) = (z,r)
    rw [show 2*r/2 = r by omega]
  induction w with
  | nil => rfl
  | cons v vs ih => exact congrArg₂ List.cons (h v) ih

private def weights {k : Type} [Field k] (d : ℕ) (j : Fin (d+1)) (z : k) : k :=
  ∏ h : Fin (d+1), if h=j then 1 else (z-(h.val:k))/((j.val:k)-(h.val:k))

universe u
variable {K : Type u} {k I : Type} [Field K] [LinearOrder K] [Field k]
  [CharZero k] [Fintype I] [DecidableEq I]

/-- All exterior words, all integral Q-exponents.  A scalar coefficient is
always sampled from this same component.  The shift of the surviving tag is
(Σ β)+2*Σ j.r by component_period_pos31; the nullary binary product has c=0.
The all-even shortcut is identical to interpolation at the centre node. -/
def physicalOddCF31 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (X : List (Weight.Key I)) (w : List (E P)) : (E P →₀ k) := by
  classical
  let U := Unsuspend.component A o P X
  exact if (∀ z ∈ w, z.2 % 2 = 0) then
    (Finsupp.lmapDomain k k (doubleLabel (S:=P.S))) (U (w.map halfLabel))
  else
    let d := 2*(X.length-1)+w.length
    let total := (w.map Prod.snd).sum
    Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun a : P.S => (P.size a : ℤ)) w) •
      ∑ v : (Fin w.length → Fin (d+1)),
        let t := fun i : Fin w.length => (w.get i).2/2 + ((v i).val:ℤ)
        (∏ i, weights d (v i) ((((w.get i).2 % 2 : ℤ):k)/2)) •
        (Finsupp.lmapDomain k k
          (fun z : E P => (z.1,2*z.2 + total - 2*(∑ i,t i)))) (U
          (List.ofFn fun i : Fin w.length => ((w.get i).1,t i)))

/-- An equality of entire original Finsupp outputs, for every finite
source and every even word, including negative exponents, with the SAME U. -/
theorem physicalOdd_evenInputs31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (X : List (Weight.Key I)) (w : List (E P)) :
    physicalOddCF31 A o P X (w.map (fun x => (x.1,2*x.2))) =
      (Finsupp.lmapDomain k k (fun z : E P => (z.1,2*z.2))) (Unsuspend.component A o P X w) := by
  classical
  change physicalOddCF31 A o P X (w.map doubleLabel) =
    (Finsupp.lmapDomain k k (doubleLabel (S:=P.S))) _
  have even : ∀ z ∈ w.map doubleLabel, z.2 % 2 = 0 := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
    change (2*v.2) % 2 = 0
    omega
  simp only [physicalOddCF31,if_pos even,halfDouble_word31]

/-- For a contributing original ground block Y, let a be the exterior
shift and c its period shift. Relative to the unshifted exterior letters the
ordinary degree of the inserted operation is q-|Y|+1=a+2c.  This is the
literal exponent in Unsuspend.ordinaryBrace (hence both terms of its Q₂).
Its difference from the pulled-back even exponent is an explicit multiple
of two, even for zero-ary cuts, negative exponents and odd output sectors. -/
theorem originalOdd_QTwo_cut31 {S : Type} (g : S → ℤ) (L Y R : List (S × ℤ))
    (v : S) (a c q : ℤ)
    (ha : g v + 1 = origin (fun s => g s+1) Y + a)
    (hδ : q-(Y.length:ℤ)+1 = a+2*c) :
    let d := fun s => g s+1
    let y := (v,charge true Y+2*c)
    HigherReconstruction.Characteristic.Unfold.cross true d Y + HigherReconstruction.Characteristic.Unfold.cross true d ((L++[y])++R) + Unsuspend.bullet (wt true g) q L Y R =
      HigherReconstruction.Characteristic.Unfold.cross true d ((L++Y)++R) +
        Unsuspend.bullet g q (L.map Prod.fst) (Y.map Prod.fst) (R.map Prod.fst) +
        2*((a+c)*charge true L+c*origin d R) := by
  dsimp only
  let d := fun s => g s+1
  let y : S × ℤ := (v,charge true Y+2*c)
  have h1 : origin d [y] = origin d Y+a := by
    simpa [origin,degree,d,y] using ha
  have h2 : charge true [y] = charge true Y+2*c := by
    simp [charge,step,y]
  have cx : HigherReconstruction.Characteristic.Unfold.cross true d Y + HigherReconstruction.Characteristic.Unfold.cross true d ((L++[y])++R) =
      HigherReconstruction.Characteristic.Unfold.cross true d ((L++Y)++R) + charge true L*a+2*c*origin d R := by
    simp only [HigherReconstruction.Characteristic.Unfold.cross_append,HigherReconstruction.Characteristic.Unfold.cross_one,charge_append,h1,h2]
    ring
  have bx : Unsuspend.bullet (wt true g) q L Y R =
      Unsuspend.bullet g q (L.map Prod.fst) (Y.map Prod.fst) (R.map Prod.fst) +
        (q-(Y.length:ℤ)+1)*charge true L := by
    simp only [Unsuspend.bullet,Unsuspend.internal,List.length_map,degree_wt,origin]
    ring
  change HigherReconstruction.Characteristic.Unfold.cross true d Y + HigherReconstruction.Characteristic.Unfold.cross true d ((L++[y])++R)+_ = HigherReconstruction.Characteristic.Unfold.cross true d ((L++Y)++R)+_+_
  rw [cx,bx,hδ]
  ring

#print axioms physicalOdd_evenInputs31
#print axioms originalOdd_QTwo_cut31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
