import HigherReconstruction.LHMiddle
import HigherReconstruction.HHBarGradedTotal

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular HHBarMap HHBarMap.DGSide HHPrimitive
open scoped Classical
universe u
variable {k : Type u} [Field k] {X : Anchor.Live k} {P : Anchor.Local.Coordinates X}
    (F : Anchor.Local.Fibre P)

/-- Read the actual first Taylor coefficient on a single homogeneous class. -/
theorem fibreUpSectionValue51 (n : ℤ) (h : COS.H X.val n) :
    P.r (unary F.up.f (F.frame.mark.symm (DFinsupp.single n h))) = (F.up.s n h).val := by
  let x := F.frame.mark.symm (DFinsupp.single n h)
  have fixmark : F.frame.mark x = DFinsupp.single n h := F.frame.mark.apply_symm_apply _
  have es : Anchor.Local.lift F.up.s F.frame x = DFinsupp.single n (F.up.s n h) := by
    rw [Anchor.Local.lift, LinearMap.comp_apply, LinearEquiv.coe_coe, fixmark]
    apply DFinsupp.ext
    intro j
    change F.up.s j ((DFinsupp.single n h : Π₀ i : ℤ, COS.H X.val i) j) = _
    by_cases hj : j = n
    · subst j
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne hj, DFinsupp.single_eq_of_ne hj, map_zero]
  have hr := LinearMap.congr_fun F.up.lift_read x
  change Anchor.Local.incl P.r (Anchor.Local.lift F.up.s F.frame x) = unary F.up.f x at hr
  change P.r (unary F.up.f x) = _
  rw [← hr, es, Anchor.Local.incl_single, LinearEquiv.apply_symm_apply]

private theorem fibreDownUp51 (x : Letters k F.frame.I) :
    unary F.down.f (unary F.up.f x) = x := by
  let z := Anchor.Local.lift F.up.s F.frame x
  have hu := LinearMap.congr_fun F.up.lift_read x
  change Anchor.Local.incl P.r z = unary F.up.f x at hu
  have hd := LinearMap.congr_fun
    (Anchor.Local.on_inputs (R := F.frame) P.r F.down.f F.down.read) z
  change unary F.down.f (Anchor.Local.incl P.r z) =
    F.frame.mark.symm (Anchor.Local.quotient X z) at hd
  have hc := LinearMap.congr_fun (Anchor.Local.lift_class F.up.s F.frame F.up.mark) x
  change Anchor.Local.quotient X z = F.frame.mark x at hc
  rw [← hu, hd, hc, LinearEquiv.symm_apply_apply]

/-- A boundary on the *total* raw complex reflects zero on the actual minimal fibre. -/
theorem fibreUpReflectsBoundary51 (x : Letters k F.frame.I) (v : X.val.T)
    (e : P.r (unary F.up.f x) = X.val.d v) : x = 0 := by
  letI := X.val.valid.grading.chooseDecomposition
  let K := LinearMap.ker ((unary F.down.f).comp (P.r.symm.toLinearMap.comp X.val.d))
  have zv : v ∈ K := by
    apply At.of_parts X.val.W K v
    intro n
    let y := At.part X.val.W n v
    have gy : y ∈ X.val.W n := At.part_mem _ _ _
    let c : Anchor.Local.Cy X (n+1) := ⟨X.val.d y, X.val.valid.shift gy, X.val.valid.square y⟩
    have zeroClass : (At.boundaries X.val.W X.val.d (n+1)).mkQ c = 0 := by
      apply (At.zero_iff c).mpr
      refine ⟨y, ?_, rfl⟩
      rw [show (n+1:ℤ)-1 = n by omega]
      exact gy
    change unary F.down.f (P.r.symm c.val) = 0
    rw [F.down.read (n+1) c, zeroClass, DFinsupp.single_zero, map_zero]
  change unary F.down.f (P.r.symm (X.val.d v)) = 0 at zv
  calc x = unary F.down.f (unary F.up.f x) := (fibreDownUp51 F x).symm
       _ = unary F.down.f (P.r.symm (X.val.d v)) := congrArg (unary F.down.f) (P.r.eq_symm_apply.mpr e)
       _ = 0 := zv

/-- Conversely, every cycle in the actual raw total complex is this up arrow
on a minimal letter vector plus a genuine raw boundary. -/
theorem fibreUpCoversCycles51 (v : X.val.T) (hv : X.val.d v = 0) :
    ∃ x : Letters k F.frame.I, ∃ a : X.val.T, P.r (unary F.up.f x) + X.val.d a = v := by
  letI := X.val.valid.grading.chooseDecomposition
  let u := P.r.toLinearMap.comp (unary F.up.f)
  let T := LinearMap.range u ⊔ LinearMap.range X.val.d
  have inhab : v ∈ T := by
    apply At.of_parts X.val.W T v
    intro n
    let y := At.part X.val.W n v
    have dy : X.val.d y = 0 := At.part_closed X.val.W X.val.d
      (fun _ _ h => X.val.valid.shift h) n v hv
    let c : Anchor.Local.Cy X n := ⟨y, At.part_mem _ _ _, dy⟩
    let h := (At.boundaries X.val.W X.val.d n).mkQ c
    let x := F.frame.mark.symm (DFinsupp.single n h)
    have ex : u x = (F.up.s n h).val := fibreUpSectionValue51 F n h
    have ez : (At.boundaries X.val.W X.val.d n).mkQ (c - F.up.s n h) = 0 := by
      rw [map_sub, F.up.mark]
      exact sub_self h
    obtain ⟨a, _, ea⟩ := (At.zero_iff _).mp ez
    change X.val.d a = y - (F.up.s n h).val at ea
    apply Submodule.mem_sup.mpr
    exact ⟨u x, ⟨x,rfl⟩, X.val.d a, ⟨a,rfl⟩, by rw [ex,ea]; abel⟩
  obtain ⟨_, ⟨x,rfl⟩, _, ⟨a,rfl⟩, e⟩ := Submodule.mem_sup.mp inhab
  exact ⟨x,a,e⟩

#print axioms fibreUpSectionValue51
#print axioms fibreUpReflectsBoundary51
#print axioms fibreUpCoversCycles51
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
