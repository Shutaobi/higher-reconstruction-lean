import HigherReconstruction.PeifferBarSections

/-!
# The ternary operation is forced by every labeled bar comparison

An arbitrary strictly unital degree-preserving A∞ arrow to the two-term
dg side already selects its own section and lift. Its unary map on
degree −1 cycles is the only extra label supplied here. Neither a
comparison of Hochschild classes nor a BKS equation is assumed.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

open TwoTerm
namespace Decode
variable {P : Chart k A M} {Q : Chart k Λ D}
  {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M} {m : a.cycles}
  (t : Transition (source P a m) (target X Q))


variable (p : Coefficients X s a)

/-- In the two-term target, no degree −1 boundaries remain.
Thus this is just the specified identification on H⁻¹. -/
def OddLabel : Prop := ∀ b : M, (first P Q t.f (0,b)).2 = ι p b

theorem canonical_label (P : Chart k A M) (Q : Chart k Λ D) (u : X.Choice) :
    OddLabel (comparison P Q p u) p := by
  intro b
  change (Q.ev (unary (comparison P Q p u).f (P.ev.symm (0,b)))).2 = _
  rw [comparison_unary, LinearEquiv.apply_symm_apply]
  rfl

theorem gamma_base (lab : OddLabel t p) (i j l : P.E) :
    gamma X.act (choices t).σ (fun x y => (choices t).v x y) (P.e i) (P.e j) (P.e l) =
      -ι p (m.val (P.e i) (P.e j) (P.e l)) := by
  have e := bars t [.inl i,.inl j,.inl l]
  rw [Coeff.expand₃,Coeff.insert₃,P.elt_left,P.elt_left,P.elt_left,low_even,low_even,low_c] at e
  have tw : twist (k:=k) (P.e i,(0:M)) = -(P.e i,0) := by simp [twist_apply]
  have z₁ := second_odd P Q t.f t.grade (.inl i) (.inl j)
  have z₂ := second_odd P Q t.f t.grade (.inl j) (.inl l)
  rw [P.elt_left,P.elt_left] at z₁ z₂
  simp only [coeff,dg,LinearMap.comp_apply,LinearMap.zero_apply,tw,map_neg,LinearMap.neg_apply,
    map_zero,zero_add,add_zero,neg_neg,neg_zero,tri_apply,ternary] at e
  have h := congrArg Prod.snd e
  simp only [Prod.snd_add,Prod.snd_neg,μ_apply,twist_apply,z₁,z₂,map_zero,neg_zero,
    AddMonoidHom.zero_apply,zero_add,add_zero,map_neg,AddMonoidHom.neg_apply,lab _] at h
  let x := P.e i
  let y := P.e j
  let z := P.e l
  let G := fun x y => (second P Q t.f (x,0) (y,0)).2
  change X.act.R (section₀ t z) (G x y) + -X.act.L (section₀ t x) (G y z) =
      -(G (x*y) z) + -(ι p (m.val x y z)) + G x (y*z) at h
  change X.act.L (section₀ t x) (-(G y z)) - (-G (x*y) z) + (-G x (y*z)) -
    X.act.R (section₀ t z) (-(G x y)) = -ι p (m.val x y z)
  rw [map_neg,map_neg]
  calc
    _ = (X.act.R (section₀ t z) (G x y) + -X.act.L (section₀ t x) (G y z)) +
        G (x*y) z - G x (y*z) := by abel
    _ = _ := by rw [h]; abel

theorem cycle_ext (P : Chart k A M) {m n : a.cycles}
    (eq : ∀ i j l, m.val (P.e i) (P.e j) (P.e l) = n.val (P.e i) (P.e j) (P.e l)) : m = n := by
  have same : tri a m = tri a n := by
    apply (P.e.prod P.l).ext
    intro i
    apply (P.e.prod P.l).ext
    intro j
    apply (P.e.prod P.l).ext
    intro l
    have e (b : P.Idx) : (P.e.prod P.l) b = P.elt b := by
      rw [Chart.elt,Chart.ev,← (P.e.prod P.l).repr_self,LinearEquiv.symm_apply_apply]
    rw [e,e,e]
    cases i <;> cases j <;> cases l <;>
      simp [Chart.elt_left, Chart.elt_right, tri_apply, ternary,eq,
        (vanishes a m _ _).1,(vanishes a m _ _).2.1,(vanishes a m _ _).2.2,
        (vanishes a n _ _).1,(vanishes a n _ _).2.1,(vanishes a n _ _).2.2]
  apply Subtype.ext
  funext x y z
  exact congrArg (fun L => (L (x,0) (y,0) (z,0)).2) same

theorem recover_ternary (lab : OddLabel t p) : m = minimal p (choices t) := by
  apply cycle_ext P
  intro i j l
  have eq := congrArg p.project (gamma_base t p lab i j l)
  rw [map_neg,project_ι] at eq
  change (p.cycle (choices t)).val (P.e i) (P.e j) (P.e l) = -m.val (P.e i) (P.e j) (P.e l) at eq
  change _ = -(p.cycle (choices t)).val (P.e i) (P.e j) (P.e l)
  rw [eq,neg_neg]

theorem kappa (lab : OddLabel t p) (u : X.Choice) : a.kappa m = -a.kappa (p.cycle u) :=
  (congrArg a.kappa (recover_ternary t p lab)).trans (signed_kappa p (choices t) u)

theorem cyclic (lab : OddLabel t p) (u : X.Choice) :
    FixedPhi.cyclic C (a.kappa (p.cycle u)) = FixedPhi.cyclic C (a.kappa m) :=
  (same_cyclic p (choices t) u).trans
    (congrArg (fun n => FixedPhi.cyclic C (a.kappa n)) (recover_ternary t p lab).symm)

#print axioms gamma_base
#print axioms recover_ternary
#print axioms kappa
#print axioms cyclic
end Decode
end HigherReconstruction.PeifferBar

