import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.PaperJoins.Sec031ActualOriginalCliffordAllSourceGradings
import HigherReconstruction.DiagonalNormalSingleton
import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalCliffordProductAndMovedDifferential

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow



section NativeCut
variable {S k : Type} [Field k]

def normalReadClifford31 (g : S→ℤ) (f : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ))
    (w : List (S×ℤ)) : S→₀ k :=
  koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true
    (fun s=>g s+1) w) • HigherReconstruction.Characteristic.Unfold.forget (f w)

def NativeCutRates31 (g : S→ℤ) (q c : ℤ) (h : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ)) : Prop :=
  ∀ (w : List (S×ℤ)) (z : S×ℤ), z∈(h w).support →
    z.2=charge true w+2*c ∧
      g z.1+1=origin (fun s=>g s+1) w+(q-(w.length:ℤ)+1-2*c)

private theorem native_scalar_cancel_at_actual_coordinate31
    (g : S→ℤ) (q c : ℤ) (l Y r : List (S×ℤ)) (v : S)
    (ha : g v+1=origin (fun s=>g s+1) Y+(q-(Y.length:ℤ)+1-2*c)) :
    let d := fun s:S=>g s+1
    let y := (v,charge true Y+2*c)
    koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d ((l++Y)++r)) *
      koszulSign k (Unsuspend.bullet (wt true g) q l Y r) =
    (koszulSign k (Unsuspend.bullet g q (l.map Prod.fst) (Y.map Prod.fst) (r.map Prod.fst)) *
      koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d Y)) *
      koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d (l++y::r)) := by
  let d := fun s:S=>g s+1
  let y := (v,charge true Y+2*c)
  let a := q-(Y.length:ℤ)+1-2*c
  let CX := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d ((l++Y)++r))
  let CY := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d Y)
  let CM := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d (l++y::r))
  let B := koszulSign k (Unsuspend.bullet (wt true g) q l Y r)
  let b := koszulSign k (Unsuspend.bullet g q (l.map Prod.fst) (Y.map Prod.fst) (r.map Prod.fst))
  have width : q-(Y.length:ℤ)+1=a+2*c := by dsimp [a]; ring
  have cc := originalOdd_QTwo_cut31 g l Y r v a c q ha width
  dsimp only at cc
  have merge : (l++[y])++r=l++y::r := by simp
  have e : CY*CM*B=CX*b := by
    change koszulSign k _ * koszulSign k _ * koszulSign k _ = koszulSign k _ * koszulSign k _
    rw [← HigherReconstruction.BarMarked.koszulSign_add,← HigherReconstruction.BarMarked.koszulSign_add,
        ← HigherReconstruction.BarMarked.koszulSign_add]
    apply HigherReconstruction.Characteristic.Unfold.sign_congr
    rw [← merge,cc]
    dsimp only [d]
    unfold Int.ModEq
    omega
  have B2 : B*B=1 := Weight.sign_square _
  have b2 : b*b=1 := Weight.sign_square _
  have v : CY*CM=(CX*b)*B := calc
    CY*CM = (CY*CM)*(B*B) := by rw [B2,mul_one]
    _ = (CY*CM*B)*B := by ring
    _ = _ := congrArg (·*B) e
  change CX*B=b*CY*CM
  calc
    CX*B = (b*b)*(CX*B) := by rw [b2,one_mul]
    _ = b*((CX*b)*B) := by ring
    _ = b*(CY*CM) := congrArg (fun t:k=>b*t) v.symm
    _ = b*CY*CM := by ring

/-- Termwise identity for a genuine ordinary brace, without a hypothetical
comparison of the two braces themselves. The two hypotheses are only the
inner operation's actual Fourier and ordinary grade. The outer operation
is arbitrary; every Fourier label on the left is retained before projection. -/
theorem actual_clifford_projected_one_cut31
    (g : S→ℤ) (q c : ℤ) (f h : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ))
    (grades : NativeCutRates31 g q c h) (l Y r : List (S×ℤ)) :
    let d := fun u:S=>g u+1
    koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d ((l++Y)++r)) •
      HigherReconstruction.Characteristic.Unfold.forget
        (koszulSign k (Unsuspend.bullet (wt true g) q l Y r) •
          Finsupp.linearCombination k (fun z => f (l++z::r)) (h Y)) =
    koszulSign k (Unsuspend.bullet g q (l.map Prod.fst) (Y.map Prod.fst) (r.map Prod.fst)) •
      Finsupp.linearCombination k
        (fun v:S=>normalReadClifford31 g f (l++(v,charge true Y+2*c)::r))
        (normalReadClifford31 g h Y) := by
  classical
  let d := fun u:S=>g u+1
  let X := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d ((l++Y)++r))
  let y := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d Y)
  let B := koszulSign k (Unsuspend.bullet (wt true g) q l Y r)
  let b := koszulSign k (Unsuspend.bullet g q (l.map Prod.fst) (Y.map Prod.fst) (r.map Prod.fst))
  let F := Finsupp.linearCombination k (fun z:S×ℤ=>f (l++z::r))
  let H := Finsupp.linearCombination k (fun v:S=>normalReadClifford31 g f (l++(v,charge true Y+2*c)::r))
  let pi : (S×ℤ→₀k)→ₗ[k](S→₀k) := HigherReconstruction.Characteristic.Unfold.forget
  let left : (S×ℤ→₀k)→ₗ[k](S→₀k) := (X*B) • (pi.comp F)
  let right : (S×ℤ→₀k)→ₗ[k](S→₀k) := (b*y) • (H.comp pi)
  have both : left (h Y)=right (h Y) := by
    conv_lhs => rw [← Finsupp.sum_single (h Y),map_finsuppSum]
    conv_rhs => rw [← Finsupp.sum_single (h Y),map_finsuppSum]
    apply Finsupp.sum_congr
    intro z hz
    obtain ⟨ht,ha⟩ := grades Y z hz
    let v := z.1
    have ez : z=(v,charge true Y+2*c) := Prod.ext rfl ht
    let M := koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true d (l++z::r))
    have eq : X*B=(b*y)*M := by
      dsimp only [M]
      rw [ez]
      exact native_scalar_cancel_at_actual_coordinate31 g q c l Y r v ha
    simp only [left,right,F,H,LinearMap.smul_apply,LinearMap.comp_apply,
        Finsupp.linearCombination_single,show pi (Finsupp.single z ((h Y) z)) = Finsupp.single v ((h Y) z)
          from forget_single z _,map_smul]
    rw [← ez]
    change (X*B) • ((h Y) z • pi (f (l++z::r))) =
      (b*y) • ((h Y) z • (M • pi (f (l++z::r))))
    rw [eq]
    simp only [← mul_smul]
    congr 1
    ring
  change X • pi (B • F (h Y)) = b • H (y • pi (h Y))
  rw [map_smul pi,map_smul H,← mul_smul,← mul_smul]
  exact both


/-- Every cut of the actual finite native `allCuts`, with the one input
and one output crossing removed. B denotes the *ordinary* brace, not its
mean or an abstract bar representative. -/
theorem actual_odd_normalized_whole_ordinary_brace31
    (g : S→ℤ) (q c : ℤ) (f h : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ))
    (rates : NativeCutRates31 g q c h) (w : List (S×ℤ)) :
    normalReadClifford31 g (Unsuspend.ordinaryBrace (wt true g) q f h) w =
      ((allCuts w).map fun t =>
        koszulSign k (Unsuspend.bullet g q (t.1.map Prod.fst) (t.2.1.map Prod.fst) (t.2.2.map Prod.fst)) •
          Finsupp.linearCombination k (fun v:S=>normalReadClifford31 g f
            (t.1++(v,charge true t.2.1+2*c)::t.2.2))
            (normalReadClifford31 g h t.2.1)).sum := by
  classical
  rw [normalReadClifford31,Unsuspend.ordinaryBrace,map_list_sum,List.smul_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,Y,r⟩ hc
  have hw : (l++Y)++r=w := by simpa only [List.append_assoc] using cuts_eq hc
  rw [← hw]
  exact actual_clifford_projected_one_cut31 g q c f h rates l Y r

#print axioms actual_odd_normalized_whole_ordinary_brace31

#print axioms actual_clifford_projected_one_cut31
end NativeCut
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
