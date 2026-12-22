import HigherReconstruction.HHBarQuotient

/-!
# §4 (4.2): quasi-isomorphism after modding out the strict unit

Work directly with cycles and boundaries. If the differential of a lift
of a quotient cycle is a multiple of the target unit, reflection of
boundaries makes the *same* multiple of the source unit a boundary.
Subtracting its primitive gives a genuine cycle. Thus even the general
(nonminimal) argument does not require a splitting of complexes or any
assumption that the unit is not a boundary.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular

variable {k A B R U V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

/-- The ordinary injectivity and surjectivity tests for induced homology.
Their equivalence with literal bijectivity is proved below. -/
structure Quasi (d : U →ₗ[k] U) (e : V →ₗ[k] V) (F : U →ₗ[k] V) : Prop where
  inj : ∀ x, d x = 0 → ∀ y, F x = e y → ∃ a, x = d a
  surj : ∀ y, e y = 0 → ∃ x, d x = 0 ∧ ∃ z, F x + e z = y

namespace Unary

variable {d : U →ₗ[k] U} {e : V →ₗ[k] V} {F : U →ₗ[k] V}

/-- Boundaries inside cycles. If d²=0, this is just the range with codomain
restricted to cycles; taking the intersection makes the definition total. -/
def boundaries (d : U →ₗ[k] U) : Submodule k (LinearMap.ker d) :=
  (LinearMap.range d).comap (LinearMap.ker d).subtype

abbrev H (d : U →ₗ[k] U) := LinearMap.ker d ⧸ boundaries d

theorem mk_zero (x : LinearMap.ker d) :
    (boundaries d).mkQ x = 0 ↔ ∃ y, x.val = d y := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,boundaries,
    Submodule.mem_comap,LinearMap.mem_range]
  exact exists_congr fun y => eq_comm

noncomputable def cycles (c : e.comp F = F.comp d) : LinearMap.ker d →ₗ[k] LinearMap.ker e :=
  F.restrict (by
    intro x hx
    rw [LinearMap.mem_ker] at *
    change (e.comp F) x = 0
    rw [c,LinearMap.comp_apply,hx,map_zero])

noncomputable def onH (c : e.comp F = F.comp d) : H d →ₗ[k] H e :=
  (boundaries d).mapQ (boundaries e) (cycles c) (by
    intro x hx
    change ∃ y, d y = x.val at hx
    obtain ⟨y,hy⟩ := hx
    change ∃ z, e z = F x.val
    exact ⟨F y,by rw [← hy]; exact LinearMap.congr_fun c y⟩)

theorem onH_mk (c : e.comp F = F.comp d) (x : LinearMap.ker d) :
    onH c ((boundaries d).mkQ x) = (boundaries e).mkQ (cycles c x) := rfl

theorem bijective_iff (c : e.comp F = F.comp d) :
    Function.Bijective (onH c) ↔ Quasi d e F := by
  constructor
  · rintro ⟨inj,surj⟩
    constructor
    · intro x hx y hy
      let z : LinearMap.ker d := ⟨x,hx⟩
      apply (mk_zero z).mp
      apply inj
      rw [onH_mk,map_zero,mk_zero]
      exact ⟨y,hy⟩
    · intro y hy
      let z : LinearMap.ker e := ⟨y,hy⟩
      obtain ⟨q,hq⟩ := surj ((boundaries e).mkQ z)
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        change onH c ((boundaries d).mkQ x) = _ at hq
        rw [onH_mk] at hq
        have he : (boundaries e).mkQ (z - cycles c x) = 0 := by rw [map_sub, hq, sub_self]
        obtain ⟨t,ht⟩ := (mk_zero _).mp he
        change y - F x.val = e t at ht
        exact ⟨x.val,x.property,t,by rw [← ht]; abel⟩
  · intro q
    constructor
    · have hker : ∀ x : H d, onH c x = 0 → x = 0 := by
        intro x hx
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          change onH c ((boundaries d).mkQ x) = 0 at hx
          rw [onH_mk,mk_zero] at hx
          obtain ⟨y,hy⟩ := hx
          exact (mk_zero x).mpr (q.inj _ x.property y hy)
      intro a b h
      apply sub_eq_zero.mp
      apply hker
      rw [map_sub, h, sub_self]
    · intro x
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        obtain ⟨z,hz,t,ht⟩ := q.surj _ y.property
        let w : LinearMap.ker d := ⟨z,hz⟩
        refine ⟨(boundaries d).mkQ w, ?_⟩
        change onH c ((boundaries d).mkQ w) = (boundaries e).mkQ y
        rw [onH_mk,eq_comm,← sub_eq_zero,← map_sub,mk_zero]
        exact ⟨t,by change y.val - F z = e t; rw [← ht]; abel⟩

theorem minimal_iff (m : d = 0) : Quasi d e F ↔
    (∀ x y, F x = e y → x = 0) ∧ (∀ z, e z = 0 → ∃ x y, F x + e y = z) := by
  subst d
  constructor
  · intro q
    refine ⟨fun x y hy => ?_,fun z hz => ?_⟩
    · obtain ⟨a,ha⟩ := q.inj _ rfl y hy
      exact ha
    · obtain ⟨x,_,h⟩ := q.surj z hz
      exact ⟨x,h⟩
  · rintro ⟨hi,hs⟩
    refine ⟨fun x _ y hy => ⟨0,hi x y hy⟩,fun z hz => ?_⟩
    obtain ⟨x,h⟩ := hs z hz
    exact ⟨x,rfl,h⟩

end Unary

namespace Model

variable (M : Model k A R) (N : Model k B R)
  {f : List A → Letters k B} (st : Strict M.u N.u f)
  (amap : N.b.comp (expand f) = (expand f).comp M.b)

theorem d₁_unit : M.d₁ (Finsupp.single M.u 1) = 0 := by rw [d₁,unary_single,M.unitUnary]

theorem unit_zero : (unitLine k M.u).mkQ (Finsupp.single M.u 1) = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (by simp)

include st amap in
theorem reduced_quasi (q : Quasi M.d₁ N.d₁ (unary f)) :
    Quasi M.reducedD N.reducedD (reducedUnary st) := by
  have chain (x : Letters k A) : N.d₁ (unary f x) = unary f (M.d₁ x) :=
    LinearMap.congr_fun (M.d₁_unary N amap) x
  have unit : unary f (Finsupp.single M.u 1) = Finsupp.single N.u 1 := by
    rw [unary_single,st.unit]
  constructor
  · intro x hx y hy
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        change (unitLine k M.u).mkQ (M.d₁ x) = 0 at hx
        rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,unitLine,
          Submodule.mem_span_singleton] at hx
        obtain ⟨c,hc⟩ := hx
        change (unitLine k N.u).mkQ (unary f x) = (unitLine k N.u).mkQ (N.d₁ y) at hy
        rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
          unitLine,Submodule.mem_span_singleton] at hy
        obtain ⟨a,ha⟩ := hy
        have hfx := (sub_eq_iff_eq_add.mp ha.symm)
        have zero : c • Finsupp.single N.u (1:k) = 0 := by
          rw [← unit,← map_smul,hc,← chain,hfx,map_add,map_smul,N.d₁_unit,smul_zero,
            zero_add,← LinearMap.comp_apply,N.d₁_sq,LinearMap.zero_apply]
        have cz : c = 0 := by
          have h := congrArg (fun t : Letters k B => t N.u) zero
          simpa using h
        have cyc : M.d₁ (x - a • Finsupp.single M.u 1) = 0 := by
          rw [map_sub, map_smul,M.d₁_unit,smul_zero,sub_zero,← hc,cz,zero_smul]
        have bnd : unary f (x - a • Finsupp.single M.u 1) = N.d₁ y := by
          rw [map_sub,map_smul,unit,hfx]; abel
        obtain ⟨z,hz⟩ := q.inj _ cyc y bnd
        refine ⟨(unitLine k M.u).mkQ z,?_⟩
        change (unitLine k M.u).mkQ x = (unitLine k M.u).mkQ (M.d₁ z)
        rw [← hz,map_sub,map_smul,M.unit_zero,smul_zero,sub_zero]
  · intro y hy
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      change (unitLine k N.u).mkQ (N.d₁ y) = 0 at hy
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,unitLine,
        Submodule.mem_span_singleton] at hy
      obtain ⟨c,hc⟩ := hy
      have hs : M.d₁ (c • Finsupp.single M.u 1) = 0 := by
        rw [map_smul,M.d₁_unit,smul_zero]
      have he : unary f (c • Finsupp.single M.u 1) = N.d₁ y := by rw [map_smul,unit,hc]
      obtain ⟨w,hw⟩ := q.inj _ hs y he
      have cyc : N.d₁ (y - unary f w) = 0 := by
        rw [map_sub,chain,← hw,he,sub_self]
      obtain ⟨x,hx,z,hz⟩ := q.surj _ cyc
      refine ⟨(unitLine k M.u).mkQ (x+w),?_, (unitLine k N.u).mkQ z,?_⟩
      · rw [reducedD_mk,map_add,hx,zero_add,← hw,map_smul,M.unit_zero,smul_zero]
      · change (unitLine k N.u).mkQ (unary f (x+w)) + (unitLine k N.u).mkQ (N.d₁ z) =
          (unitLine k N.u).mkQ y
        rw [← map_add,map_add (unary f),add_right_comm,hz,sub_add_cancel]

include st amap in
theorem reduced_bijective (q : Function.Bijective (Unary.onH (M.d₁_unary N amap))) :
    Function.Bijective (Unary.onH (M.reducedD_unary N st amap)) :=
  (Unary.bijective_iff _).mpr (M.reduced_quasi N st amap ((Unary.bijective_iff _).mp q))

end Model
end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.Unary.bijective_iff
#print axioms HigherReconstruction.HHBarMap.Model.reduced_quasi
#print axioms HigherReconstruction.HHBarMap.Model.reduced_bijective
