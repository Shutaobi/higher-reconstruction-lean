import HigherReconstruction.PaperJoins.Sec031ActualBothSingletonBracePeriodsAffine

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

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow


section NativeOddTheorem
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

omit [CharZero k] in
private theorem native_normalRead_smul31 {S : Type} (g : S→ℤ)
    (f : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ)) (c : k) (w : List (S×ℤ)) :
    normalReadClifford31 g (c • f) w=c • normalReadClifford31 g f w := by
  rw [normalReadClifford31,Pi.smul_apply,map_smul,normalReadClifford31,smul_comm]

omit [CharZero k] in
private theorem native_normalRead_sub31 {S : Type} (g : S→ℤ)
    (f h : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ)) (w : List (S×ℤ)) :
    normalReadClifford31 g (f-h) w=normalReadClifford31 g f w-normalReadClifford31 g h w := by
  simp only [normalReadClifford31,Pi.sub_apply,map_sub,smul_sub]

/-- All original j.s, r and j.e; full root-Clifford PBW algebra including
every word with mixed exterior labels and negative odd/even periods. No
hypothesis of source-affinity, closedness, or reconstructed Stokes law. -/
theorem actual_original_odd_QTwo_all_singletons_all_words31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) :
    Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg j.s j.r) (actualOrdinaryOddProduct31 P)
      (physicalOddCF31 A o P [j])=0 := by
  classical
  funext W
  change (Unsuspend.Q₂ (wt true P.g) 1 (Weight.deg j.s j.r) (actualOrdinaryOddProduct31 P)
      (physicalOddCF31 A o P [j])) W=0
  induction W using List.ofFnRec with
  | h n u =>
    let x (i : Fin n) := (u i).1
    let w : nativeTaggedWord31 P.S n := List.ofFn fun i => (x i,fun b : Fin n→ℤ=>b i)
    have good : nativeAdmissiblePeriodWord31 k w := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact true_period_affine_ground_coordinate31 i
    let g := wt true P.g
    let p := Weight.deg j.s j.r
    let U := physicalOddCF31 A o P [j]
    let M := actualOrdinaryOddProduct31 P
    let one := koszulSign k (1:ℤ)
    let s := koszulSign k (1*p)
    let A₁ (b : Fin n→ℤ) := normalReadClifford31 P.g (Unsuspend.ordinaryBrace g p M U)
      (nativeEvaluatePeriodWord31 w b)
    let A₂ (b : Fin n→ℤ) := normalReadClifford31 P.g (Unsuspend.ordinaryBrace g 1 U M)
      (nativeEvaluatePeriodWord31 w b)
    obtain ⟨a₁,a₂⟩ := original_actual_both_braces_affine_after_normalization31 A o P j w good
    let V := truePeriodAffine31 k (P.S→₀ k) n
    have h₁ : A₁ ∈ V := a₁
    have h₂ : A₂ ∈ V := a₂
    have hs₂ : s • A₂ ∈ V := V.smul_mem s h₂
    have hsub : A₁ - s • A₂ ∈ V := V.sub_mem h₁ hs₂
    have affine : one • (A₁ - s • A₂) ∈ truePeriodAffine31 k (P.S→₀ k) n :=
      V.smul_mem one hsub
    have bare (b : Fin n→ℤ) : nativeEvaluatePeriodWord31 w b=List.ofFn fun i=>(x i,b i) := by
      exact (List.ofFn_comp' (fun i : Fin n => (x i,fun b : Fin n→ℤ=>b i))
        (fun a => (a.1,a.2 b))).symm
    have same : original_QTwo_residual_over_periods31 A o P j x=one • (A₁ - s • A₂) := by
      funext b
      change normalReadClifford31 P.g (Unsuspend.Q₂ g 1 p M U) (List.ofFn fun i=>(x i,b i))=_
      rw [←bare b,Unsuspend.Q₂,native_normalRead_smul31,Unsuspend.gersten,native_normalRead_sub31,
          native_normalRead_smul31]
      rfl
    rw [←same] at affine
    obtain ⟨C,L,ha⟩ := affine
    have res := unprojected_odd_QTwo_from_actual_residual_affinity31 A o P j x ⟨C,L,ha⟩
       (fun i=>(u i).2)
    exact res

#print axioms actual_original_odd_QTwo_all_singletons_all_words31
end NativeOddTheorem

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
