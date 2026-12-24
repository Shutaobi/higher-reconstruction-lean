import HigherReconstruction.PaperJoins.Sec031TrueOddGraphExtensionAsLinearOperatorAndAffirmedKoszulSymmetry
import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofSymPolynomial
import HigherReconstruction.HHAngularCFApplication
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 800000

/-- A surviving coefficient must come from an actual nonzero original even
coefficient on the same ground exterior word; its Fourier change is doubled exactly. -/
def actualEvenSourceForOddSupport31 (P : Palette k I) (u : Arrays P) (w : List (E P)) (z : E P) : Prop :=
  ∃ (v : List (E P)) (a : E P), a∈(u v).support ∧ v.map Prod.fst=w.map Prod.fst ∧
    a.1=z.1 ∧ z.2-(w.map Prod.snd).sum=2*(a.2-(v.map Prod.snd).sum)

private def outputSupportPredicate31 {V : Type} (F : Type) [Field F] (Q : V→Prop) :
    Submodule F (V→₀F) where
  carrier := {v | ∀a,¬Q a→v a=0}
  zero_mem' := by intro a _; rfl
  add_mem' := by intro u v hu hv a h; rw [Finsupp.add_apply,hu _ h,hv _ h,add_zero]
  smul_mem' := by intro c v h a ha; rw [Finsupp.smul_apply,h _ ha,smul_zero]

private theorem actual_relabel_preserves_visible_support31 {V : Type} (F : Type) [Field F]
    (Q : V→Prop) (p : V→V) (v : V→₀F) (h : ∀a∈v.support,Q (p a)) :
    Finsupp.lmapDomain F F p v∈outputSupportPredicate31 F Q := by
  classical
  rw [← Finsupp.sum_single v,map_finsuppSum]
  apply (outputSupportPredicate31 F Q).sum_mem
  intro a ha
  change Finsupp.mapDomain p (Finsupp.single a (v a))∈_
  rw [Finsupp.mapDomain_single]
  intro b hb
  have ne : p a≠b := fun e=>hb (e ▸ h a ha)
  simp only [Finsupp.single_apply,if_neg ne]

private theorem original_even_half_period_sum31 {V : Type} (w : List (V×ℤ))
    (h : ∀z∈w,z.2%2=0) :
    (w.map Prod.snd).sum=2*((w.map (fun z=>(z.1,z.2/2))).map Prod.snd).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hx := h x List.mem_cons_self
    have hw := ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- No sampling or polynomiality assumption on the even array. Mixed tags,
negative tags, empty words and arbitrary source arity are all permitted. -/
theorem original_arity_linear_lift_every_support_has_an_actual_witness31
    (P : Palette k I) (n : ℕ) (u : Arrays P) (w : List (E P)) (z : E P)
    (hz : z∈(originalOddIntegralExtensionL31 P n u w).support) :
    actualEvenSourceForOddSupport31 P u w z := by
  classical
  let Q := actualEvenSourceForOddSupport31 P u w
  let H := outputSupportPredicate31 k Q
  have mem : originalOddIntegralExtensionL31 P n u w∈H := by
    change originalOddInterpolationReadL31 P n w u∈H
    unfold originalOddInterpolationReadL31
    dsimp only
    split
    next he =>
      let v := w.map (fun x : E P=>(x.1,x.2/2))
      change Finsupp.lmapDomain k k (fun x : E P=>(x.1,2*x.2)) (u v)∈H
      apply actual_relabel_preserves_visible_support31
      intro a ha
      refine ⟨v,a,ha,?_,rfl,?_⟩
      · simp only [v,List.map_map,Function.comp_def]
      have e := original_even_half_period_sum31 w he
      change 2*a.2-(w.map Prod.snd).sum=2*(a.2-(v.map Prod.snd).sum)
      change (w.map Prod.snd).sum=2*(v.map Prod.snd).sum at e
      rw [e,mul_sub]
    next _ =>
      simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
      apply H.smul_mem
      apply H.sum_mem
      intro b _
      apply H.smul_mem
      let t (i : Fin w.length) : ℤ:=(w.get i).2/2+((b i).val:ℤ)
      let v := List.ofFn fun i : Fin w.length=>((w.get i).1,t i)
      apply actual_relabel_preserves_visible_support31
      intro a ha
      refine ⟨v,a,ha,?_,rfl,?_⟩
      · calc
          v.map Prod.fst = List.ofFn (fun i : Fin w.length=>(w.get i).1) :=
            (List.ofFn_comp' (fun i : Fin w.length=>((w.get i).1,t i)) Prod.fst).symm
          _ = (List.ofFn w.get).map Prod.fst := List.ofFn_comp' w.get Prod.fst
          _ = _ := by rw [List.ofFn_get]
      have charge : (v.map Prod.snd).sum=∑i,t i :=
        (congrArg List.sum (List.ofFn_comp' (fun i : Fin w.length=>((w.get i).1,t i)) Prod.snd).symm).trans
          (Fin.sum_ofFn t)
      change (2*a.2+(w.map Prod.snd).sum-2*(∑i,t i))-(w.map Prod.snd).sum =
        2*(a.2-(v.map Prod.snd).sum)
      rw [charge]
      ring
  by_contra h
  exact Finsupp.mem_support_iff.mp hz (mem z h)

/-- Without any weight, grade or kernel assumption, outputs of the original
linear interpolation have the actual fixed Clifford parity. -/
theorem originalArityLiftAlwaysActuallyFixed31 (P : Palette k I) (n : ℕ) (u : Arrays P) :
    Fixed (originalOddIntegralExtensionL31 P n u) := by
  apply bidegree_fixed P
  intro w z hz
  obtain ⟨v,a,_,_,_,e⟩ := original_arity_linear_lift_every_support_has_an_actual_witness31 P n u w z hz
  rw [character]
  change Even (z.2-(w.map Prod.snd).sum)
  exact ⟨a.2-(v.map Prod.snd).sum,by omega⟩

#print axioms original_arity_linear_lift_every_support_has_an_actual_witness31
#print axioms originalArityLiftAlwaysActuallyFixed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
