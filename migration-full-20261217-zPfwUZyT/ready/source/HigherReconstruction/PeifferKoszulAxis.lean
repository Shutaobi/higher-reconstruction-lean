import HigherReconstruction.PeifferKoszulLength
import HigherReconstruction.PeifferNodeSkewBound

/-! # The sign point cuts out a regular sequence (a,b,s)
The three parameters are those of the actual skew chart. The split
obstruction uses only their images in the residue field. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Reflection
open FiniteQuotient PowerSeries RegularOps
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
  (r : Reflection k S)

def originMap : S →+* k := constantCoeff.comp r.eval.toRingHom
def axisVar : S := r.embed X

theorem axisVar_eval : r.eval r.axisVar = X := r.cancel _
theorem origin_axisVar : r.originMap r.axisVar = 0 := by
  change constantCoeff (r.eval r.axisVar) = _
  rw [axisVar_eval,constantCoeff_X]

theorem origin_surjective : Function.Surjective r.originMap := by
  intro c
  refine ⟨r.embed (C c),?_⟩
  change constantCoeff (r.eval (r.embed (C c))) = _
  rw [r.cancel,constantCoeff_C]

variable [NeZero (2:k)]
theorem eval_negative (x : S) (h : r.σ x = -x) : r.eval x = 0 := by
  have e := r.invariant x
  rw [h,map_neg] at e
  exact cancel_two k _ ((congrArg (· + r.eval x) e.symm).trans (neg_add_cancel _))

theorem origin_a : r.originMap r.a = 0 := by
  change constantCoeff (r.eval r.a) = _
  rw [r.eval_negative _ r.neg_a,map_zero]

theorem origin_b : r.originMap r.b = 0 := by
  change constantCoeff (r.eval r.b) = _
  rw [r.eval_negative _ r.neg_b,map_zero]

theorem origin_ker (x : S) :
    r.originMap x = 0 ↔ ∃ u v w, r.a*u+r.b*v+r.axisVar*w=x := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := X_dvd_iff.mpr (show constantCoeff (r.eval x) = 0 from h)
    obtain ⟨u,v,hv⟩ := r.kernel (x-r.axisVar*r.embed t)
      (by rw [map_sub,map_mul,r.axisVar_eval,r.cancel,ht,sub_self])
    exact ⟨u,v,r.embed t,by rw [←hv,sub_add_cancel]⟩
  · rintro ⟨u,v,w,rfl⟩
    rw [map_add,map_add,map_mul,map_mul,map_mul,r.origin_a,r.origin_b,
      r.origin_axisVar,zero_mul,zero_mul,zero_mul,add_zero,add_zero]

variable {r}
def ops (P : r.Axes) : RegularOps S S where
  x := LinearMap.mul S S r.a
  y := LinearMap.mul S S r.b
  z := LinearMap.mul S S r.axisVar
  xy _ := mul_left_comm _ _ _
  xz _ := mul_left_comm _ _ _
  yz _ := mul_left_comm _ _ _
  inj := P.inj
  step := P.regular
  last a b c h := by
    change r.a*a+r.b*b=r.axisVar*c at h
    have e := congrArg r.eval h
    rw [map_add,map_mul,map_mul,map_mul,r.eval_negative _ r.neg_a,
      r.eval_negative _ r.neg_b,r.axisVar_eval,zero_mul,zero_mul,add_zero] at e
    exact r.kernel _ (X_mul_cancel (e.symm.trans (mul_zero _).symm))

variable (P : r.Axes) [Module S k] (compat : ∀ x : S, ∀ a : k, x • a = r.originMap x*a)
def koszul : LengthThree S k S (Three S) (Three S) S where
  aug := {
    toFun := r.originMap
    map_add' := map_add _
    map_smul' := fun x a => (map_mul r.originMap x a).trans (compat x _).symm }
  d₁ := (ops P).first
  d₂ := (ops P).second
  d₃ := (ops P).third
  onto := r.origin_surjective
  first x := (r.origin_ker x).trans
    ⟨fun ⟨u,v,w,h⟩ => ⟨(u,v,w),h⟩,fun ⟨⟨u,v,w⟩,h⟩ => ⟨u,v,w,h⟩⟩
  second := (ops P).first_exact
  third := (ops P).second_exact
  inject := (ops P).third_injective

include P compat in
theorem obstruction : ¬Syzygy S 2 k := by
  intro low
  obtain ⟨f,hf⟩ := (koszul P compat).splits low
  have e := hf 1
  change f (r.axisVar*1, -(r.b*1),r.a*1) = 1 at e
  rw [mul_one,mul_one,mul_one] at e
  have decom : (r.axisVar,-r.b,r.a) =
      r.axisVar • ((1:S),0,0) - r.b • ((0:S),1,0) + r.a • ((0:S),0,1) := by
    ext <;> simp
  rw [decom,map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at e
  have p := congrArg r.originMap e
  rw [map_add,map_sub,map_mul,map_mul,map_mul,r.origin_a,r.origin_b,r.origin_axisVar,
      zero_mul,zero_mul,zero_mul,sub_zero,add_zero,map_one] at p
  exact zero_ne_one p

#print axioms koszul
#print axioms obstruction
end HigherReconstruction.ResidueDual.Node.Reflection
