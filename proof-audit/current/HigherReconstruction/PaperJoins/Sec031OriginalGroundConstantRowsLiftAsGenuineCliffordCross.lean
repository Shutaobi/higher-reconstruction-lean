import HigherReconstruction.PaperJoins.Sec031TrueOddGraphExtensionAsLinearOperatorAndAffirmedKoszulSymmetry
import HigherReconstruction.PaperJoins.Sec031OddCliffordPhysicalGridAffineFirstMoments
import HigherReconstruction.HHAngularCFPassage
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

private theorem original_same_first_component_under_relabel31 {S : Type}
    (h : S×ℤ→ℤ) (z : S×ℤ→₀k) :
    forget (Finsupp.lmapDomain k k (fun a:S×ℤ=>(a.1,h a)) z)=forget z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a c =>
    change forget (Finsupp.mapDomain _ (Finsupp.single a c))=_
    rw [Finsupp.mapDomain_single,forget_single,forget_single]

private theorem actual_ground_reperiod_keeps_fst31 {S : Type}
    (w : List (S×ℤ)) (t : Fin w.length→ℤ) :
    (List.ofFn (fun i=>((w.get i).1,t i))).map Prod.fst=w.map Prod.fst := by
  simpa only [List.map_ofFn,Function.comp_def] using
    congrArg (List.map Prod.fst) (List.ofFn_get w)

private theorem honest_cross_even_on_even_periods31 {S : Type} (g : S→ℤ)
    (w : List (S×ℤ)) (h : ∀a∈w,a.2%2=0) :
    ∃q:ℤ, HigherReconstruction.Characteristic.Unfold.cross true g w=2*q := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons x v ih =>
    have hx : x.2%2=0 := h x (by simp)
    have eq : x.2=2*(x.2/2) := by omega
    obtain ⟨a,ha⟩ := ih (fun z hz=>h z (by simp [hz]))
    refine ⟨(x.2/2)*origin g v+a,?_⟩
    simp only [HigherReconstruction.Characteristic.Unfold.cross,step,one_mul,ha]
    calc
      x.2*origin g v+2*a = (2*(x.2/2))*origin g v+2*a :=
        congrArg (fun t:ℤ => t*origin g v+2*a) eq
      _ = _ := by ring

/-- Constant-in-ground-period rows means the actual *forgotten* exterior coefficients are
constant, not that their true Fourier output labels are constant. The lift recovers the
ungrounded original operation with its original Clifford crossing on every ground word. -/
theorem original_real_linear_lift_of_a_ground_constant_row31 [CharZero k]
    (P : Palette k I) (n : ℕ) (u : Arrays P) (c : List P.S→P.S→₀k)
    (hu : ∀w,forget (u w)=c (w.map Prod.fst)) (w : List (E P)) :
    forget (originalOddIntegralExtensionL31 P n u w) =
      Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun s:P.S=>(P.size s:ℤ)) w) •
        c (w.map Prod.fst) := by
  classical
  let g := fun s:P.S=>(P.size s:ℤ)
  let d:=2*(n-1)+w.length
  let z (a:Fin w.length) : k := (((w.get a).2%2:ℤ):k)/2
  let sample (v:Fin w.length→Fin (d+1)) (a:Fin w.length) : ℤ := (w.get a).2/2+(v a).val
  change forget (originalOddInterpolationReadL31 P n w u)=_
  unfold originalOddInterpolationReadL31
  dsimp only
  split
  next h =>
    have ha : Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true g w) = 1 := by
      obtain ⟨a,e⟩:=honest_cross_even_on_even_periods31 g w h
      rw [e]
      change koszulSign k (2*a)=1
      exact (sign_congr (k:=k) (p:=2*a) (q:=0) (by unfold Int.ModEq; omega)).trans sign_zero
    change forget (Finsupp.lmapDomain k k (fun a:E P=>(a.1,2*a.2))
      (u (w.map (fun a:E P=>(a.1,a.2/2))))) = Weight.χ k _ • _
    rw [original_same_first_component_under_relabel31,hu,ha,one_smul]
    simp only [List.map_map,Function.comp_def]
  next _ =>
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    change forget (Weight.χ k _ • ∑v:Fin w.length→Fin (d+1),
      (∏i,graphNodeWeight31 d (v i) (z i)) •
      (Finsupp.lmapDomain k k (fun a:E P=>(a.1,2*a.2+(w.map Prod.snd).sum-2*(∑ i,sample v i))))
        (u (List.ofFn fun i=>((w.get i).1,sample v i)))) = _
    simp only [map_smul,map_sum,original_same_first_component_under_relabel31,hu,
      actual_ground_reperiod_keeps_fst31,←Finset.sum_smul,original_grid_zeroth_moment31,one_smul]

#print axioms original_real_linear_lift_of_a_ground_constant_row31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
