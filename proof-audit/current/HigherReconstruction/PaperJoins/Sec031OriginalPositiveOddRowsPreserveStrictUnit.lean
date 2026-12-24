import HigherReconstruction.PaperJoins.Sec031OriginalFirstTaylorFromActualMixedAndCliffordCuts
import HigherReconstruction.HHAngularCFApplication

/-! Strict unit normalization is proved for the actual positive-source odd
table. At a true unit ground slot its sample has t=0 when the index is zero;
for every other index the corresponding cardinal polynomial vanishes at 0. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators

private def physicalCardinal31 {k : Type} [Field k] (d : ℕ) (j : Fin (d+1)) (z : k) : k :=
  ∏ b : Fin (d+1), if b=j then 1 else (z-(b.val:k))/((j.val:k)-(b.val:k))

private theorem cardinal_zero_at_unit31 {k : Type} [Field k] (d : ℕ) (j : Fin (d+1))
    (h : j ≠ 0) : physicalCardinal31 d j (0:k) = 0 := by
  classical
  unfold physicalCardinal31
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d+1)))
  simp [Ne.symm h]

universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]

theorem physical_even_actual_positive_normal31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (js : List (Weight.Key I)) (nonempty : js ≠ []) :
    norm (P.u,0) (Unsuspend.component A o P js) := by
  have he : TaylorAt A o P js = Grid.Sym.average (top o P A.volumes) js := by
    rw [Unsuspend.taylor_eq]
    change (if js = [] then _ else _) = _
    rw [if_neg nonempty]
  rw [← Unsuspend.undo_taylor A o P]
  intro w hw
  change koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • (TaylorAt A o P js w) = 0
  rw [he,tail_norm P (Unsuspend.top_tail A o P 2 js) w hw,smul_zero]

theorem original_physical_odd_positive_normal31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (js : List (Weight.Key I)) (nonempty : js ≠ []) :
    norm (P.u,0) (physicalOddCF31 A o P js) := by
  classical
  let U := Unsuspend.component A o P js
  have good : norm (P.u,0) U := physical_even_actual_positive_normal31 A o P js nonempty
  intro w hw
  let d := 2*(js.length-1)+w.length
  let z (a : Fin w.length) : k := (((w.get a).2 % 2 : ℤ):k)/2
  let t (v : Fin w.length → Fin (d+1)) (a : Fin w.length) : ℤ :=
    (w.get a).2 / 2 + ((v a).val:ℤ)
  let weight (v : Fin w.length → Fin (d+1)) := ∏ a,physicalCardinal31 d (v a) (z a)
  let row (v : Fin w.length → Fin (d+1)) := Finsupp.lmapDomain k k
    (fun q : E P => (q.1,2*q.2+(w.map Prod.snd).sum-2*(∑ a,t v a)))
    (U (List.ofFn fun a => ((w.get a).1,t v a)))
  obtain ⟨a,ha⟩ := List.get_of_mem hw
  unfold physicalOddCF31
  dsimp only
  split
  next _ =>
    have hu : (P.u,0) ∈ w.map (fun q : E P => (q.1,q.2/2)) := by
      exact List.mem_map.mpr ⟨(P.u,0),hw,by simp⟩
    change Finsupp.lmapDomain k k _ (U (w.map (fun q : E P => (q.1,q.2/2)))) = 0
    rw [good _ hu,map_zero]
  next _ =>
    change _ • (∑ v : Fin w.length → Fin (d+1), weight v • row v) = 0
    suffices h : (∑ v : Fin w.length → Fin (d+1), weight v • row v) = 0 by
      rw [h,smul_zero]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v a = 0
    · have hu : (P.u,0) ∈ List.ofFn (fun b => ((w.get b).1,t v b)) := by
        refine List.mem_ofFn.mpr ⟨a, ?_⟩
        change ((w.get a).1, (w.get a).2/2 + ((v a).val:ℤ)) = (P.u,0)
        rw [ha,hv]
        norm_num
      dsimp only [row]
      rw [good _ hu,map_zero,smul_zero]
    · have hza : z a = 0 := by
        change (((w.get a).2 % 2 : ℤ):k)/2 = 0
        rw [ha]
        norm_num
      have hc : physicalCardinal31 d (v a) (z a) = 0 := by
        rw [hza]; exact cardinal_zero_at_unit31 d _ hv
      have hw0 : weight v = 0 := Finset.prod_eq_zero (Finset.mem_univ a) hc
      rw [hw0,zero_smul]

#print axioms physical_even_actual_positive_normal31
#print axioms original_physical_odd_positive_normal31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
