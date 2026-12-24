import HigherReconstruction.PaperJoins.Sec031GenuineOddQTwoVanishesEntirelyOnEveryEvenWord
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
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow



/-- No retained period or Clifford square-root label after this projection;
the result is the honest coefficient vector on the original PBW labels. -/
theorem forget_original_shift_double31 {F S : Type} [Field F] (n : ℤ) (a : S×ℤ →₀ F) :
    HigherReconstruction.Characteristic.Unfold.forget (shift n (double a)) =
    HigherReconstruction.Characteristic.Unfold.forget a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single a c => simp only [double_single,shift_single,forget_single]

/-- Genuine whole Clifford multiplication, now in the single exterior
coefficient space. All Fourier dependence is solely in the displayed
crossing (including negative exponents). -/
theorem original_clifford_times_coefficients31 (P : Palette k I)
    (x y : P.S) (b c : ℤ) :
    HigherReconstruction.Characteristic.Unfold.forget
      (actualOrdinaryOddProduct31 P [(x,b),(y,c)]) =
        koszulSign k (b*(P.g y+1)) • P.times x y := by
  let sx := koszulSign k (b*(P.g y+1))
  let B := P.basic.repr (x.val*y.val)
  have h : actualOrdinaryOddProduct31 P [(x,b),(y,c)] = sx • shift (b+c) (double B) := by
    change P.odd.repr (P.odd (x,b)*P.odd (y,c)) = _
    rw [P.odd_eq,P.odd_eq,side_mul _ _ _ _ _ (P.repr_sign y),map_smul,P.odd_translate]
  calc
    _ = sx • HigherReconstruction.Characteristic.Unfold.forget B := by
      rw [h,map_smul,forget_original_shift_double31]
    _ = _ := rfl

/-- For the true Q₂, knowing the exterior coefficient vector is zero is
equivalent to vanishing of the entire Fourier-tagged output. This is not
a general claim that restriction on the inputs is injective; the proof
uses the actual degree of this output at precisely this original word. -/
theorem original_full_QTwo_iff_exterior_coefficients31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) (w : List (E P)) :
    let q := Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg j.s j.r)
      (actualOrdinaryOddProduct31 P) (physicalOddCF31 A o P [j]) w
    HigherReconstruction.Characteristic.Unfold.forget q = 0 ↔ q=0 := by
  let p := Weight.deg j.s j.r
  let g := wt true P.g
  let U := physicalOddCF31 A o P [j]
  let D := δ (dg₁ P) p (Unsuspend.move g U)
  let Q := Unsuspend.Q₂ g 1 p (actualOrdinaryOddProduct31 P) U
  have ugrade : HigherReconstruction.Characteristic.ArrayGraded g p U := by
    simpa [p,g,U,Grid.index] using original_physical_odd_all_graded31 A o P [j]
  have u' := Unsuspend.shunt_graded g p U ugrade
  have d : HigherReconstruction.Characteristic.ArrayGraded g (p+1) D :=
    δ_grade (dg₁ P) u'
  have gD : HigherReconstruction.Characteristic.ArrayGraded g (p+1) (Unsuspend.move g D) :=
    Unsuspend.shunt_graded g (p+1) _ d
  have e := original_move_odd_differential31 P u'
  have twiceMove : Unsuspend.move g (Unsuspend.move g U) = U := Unsuspend.shunt_twice g U
  change Unsuspend.move g D =
      -Unsuspend.Q₂ g 1 p (actualOrdinaryOddProduct31 P) (Unsuspend.move g (Unsuspend.move g U)) at e
  rw [twiceMove] at e
  change Unsuspend.move g D=-Q at e
  rw [e] at gD
  have coords (x : E P) (hx : x∈(Q w).support) : g x=degree g w+(p+1) := by
    apply gD w x
    simpa using hx
  change HigherReconstruction.Characteristic.Unfold.forget (Q w)=0 ↔ Q w=0
  constructor
  · intro obs
    apply HigherReconstruction.Characteristic.Unfold.forget_inj true P.g (degree g w+(p+1))
      coords (by simp)
    simpa using obs
  · intro h
    rw [h,map_zero]


/-- Native normalization of the original projected defect on an indexed PBW
word; multiplying by this Koszul sign does not change whether the vector vanishes. -/
def original_QTwo_residual_over_periods31 {m : ℕ} (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) (x : Fin m→P.S)
    (b : Fin m→ℤ) : P.S →₀ k :=
  let w := List.ofFn fun i => (x i,b i)
  koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true (fun t:P.S => P.g t+1) w) •
    HigherReconstruction.Characteristic.Unfold.forget
      ((Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg j.s j.r) (actualOrdinaryOddProduct31 P)
        (physicalOddCF31 A o P [j])) w)

theorem native_all_even_residual_samples31 {m : ℕ} (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) (x : Fin m→P.S)
    (b : Fin m→ℤ) :
    original_QTwo_residual_over_periods31 A o P j x (fun i=>2*b i)=0 := by
  let w := List.ofFn fun i=> (x i,b i)
  have ew : (List.ofFn fun i => (x i,2*b i))=w.map twice := by
    exact List.ofFn_comp' (fun i : Fin m => (x i,b i)) twice
  unfold original_QTwo_residual_over_periods31
  dsimp only
  rw [ew,original_full_QTwo_all_even_PBW_words31,map_zero,smul_zero]

private theorem affine_vanishes_if_even_zero_and_units31 {K V : Type}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] {m : ℕ} (F : (Fin m→ℤ) → V)
    (C : V) (L : Fin m→V) (ha : ∀ b, F b = C+∑ i,((b i:K)/2) • L i)
    (hz : ∀ t : Fin m→ℤ,F (fun i=>2*t i)=0) :
    ∀ b,F b=0 := by
  classical
  have E := hz (fun _ => 0)
  rw [ha] at E
  have C0 : C=0 := by simpa using E
  have slope (j : Fin m) : L j=0 := by
    let a : Fin m→ℤ := fun i=>if i=j then 1 else 0
    have H := hz a
    rw [ha,C0,zero_add,Finset.sum_eq_single j] at H
    · simpa [a] using H
    · intro i _ hi
      simp [a,hi]
    · simp
  intro b
  rw [ha,C0]
  simp [slope]

/-- A quantitative sufficient condition. Only the affine dependence of the
ACTUAL normalized residual remains a hypothesis; every evaluation/anchor
and the return to the full Clifford output are internal, proved here. -/
theorem unprojected_odd_QTwo_from_actual_residual_affinity31 {m : ℕ}
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (x : Fin m→P.S)
    (hAffine : ∃ (C : P.S→₀ k) (L : Fin m→(P.S→₀ k)), ∀ b,
      original_QTwo_residual_over_periods31 A o P j x b=C+∑ i,((b i:k)/2) • L i)
    (b : Fin m→ℤ) :
    (Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg j.s j.r) (actualOrdinaryOddProduct31 P)
      (physicalOddCF31 A o P [j])) (List.ofFn fun i => (x i,b i))=0 := by
  obtain ⟨C,L,ha⟩ := hAffine
  have v := affine_vanishes_if_even_zero_and_units31 _ C L ha
    (native_all_even_residual_samples31 A o P j x) b
  let w := List.ofFn fun i => (x i,b i)
  let Q := Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg j.s j.r)
      (actualOrdinaryOddProduct31 P) (physicalOddCF31 A o P [j])
  let s := HigherReconstruction.Characteristic.Unfold.cross true (fun t:P.S=>P.g t+1) w
  change koszulSign k s • HigherReconstruction.Characteristic.Unfold.forget (Q w)=0 at v
  have cancel := congrArg (fun y : P.S →₀ k => koszulSign k s • y) v
  simp only [← mul_smul,show koszulSign k s * koszulSign k s=1 from Weight.sign_square s,
      one_smul,smul_zero] at cancel
  exact (original_full_QTwo_iff_exterior_coefficients31 A o P j w).mp cancel

#print axioms unprojected_odd_QTwo_from_actual_residual_affinity31
#print axioms original_full_QTwo_iff_exterior_coefficients31
#print axioms original_clifford_times_coefficients31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
