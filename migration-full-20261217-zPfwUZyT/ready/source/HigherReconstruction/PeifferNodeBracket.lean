import HigherReconstruction.PeifferNodeTensor
import HigherReconstruction.PeifferNodeIdeal

/-! # Balanced multiplication in skew coordinates -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open scoped TensorProduct

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
variable [NeZero (2:k)]

def br (x y : S) : W.D := W.π (Y.linL x ⊗ₜ[k] Y.linR y)

omit [NeZero (2:k)] in
theorem brL (x u y : S) : Y.br (x+u) y = Y.br x y + Y.br u y := by
  rw [br,map_add,TensorProduct.add_tmul,map_add];rfl

omit [NeZero (2:k)] in
theorem brR (x y v : S) : Y.br x (y+v) = Y.br x y + Y.br x v := by
  rw [br,map_add,TensorProduct.tmul_add,map_add];rfl

omit [NeZero (2:k)] in
theorem br0 (x : S) : Y.br 0 x = 0 := by simp [br]
omit [NeZero (2:k)] in
theorem brz (x : S) : Y.br x 0 = 0 := by simp [br]
omit [NeZero (2:k)] in
theorem brN (x y : S) : Y.br x (-y) = -Y.br x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [←Y.brR,neg_add_cancel,Y.brz]

theorem bal (x y : S) (c : r.base) : Y.br (c.val*x) y = Y.br x (c.val*y) := by
  have h := W.balance (Y.linL x) (Y.mid c) (Y.linR y)
  rw [Y.lc x _ c rfl,Y.cr y _ c (Y.commute c).symm] at h
  exact h

theorem bal' (x y c : S) (h : r.σ c=c) : Y.br (c*x) y = Y.br x (c*y) :=
  Y.bal x y ⟨c,h⟩

omit [NeZero (2:k)] in
theorem boundary (x y : S) : W.bd (Y.br x y) = Y.j x*W.e*Y.j y := by
  rw [br,W.bd_pure]
  change Y.j x*W.e*(W.e*Y.j y) = _
  rw [←mul_assoc,mul_assoc _ W.e W.e,W.he]

omit [NeZero (2:k)] in
theorem boundary_pair (x y : S) :
    W.bd (Y.br x y)+W.bd (Y.br x y) = Y.pair (x*y,x*r.σ y) := by
  rw [Y.boundary,←add_mul,←mul_add,←Y.average,mul_assoc _ (Y.z+1),
    add_mul,Y.twist,one_mul,mul_add,Y.pure,map_mul,map_mul,←mul_assoc,add_comm]

theorem span (P : W.D → Prop) (h0 : P 0) (hp : ∀ x y, P (Y.br x y))
    (ha : ∀ u v, P u → P v → P (u+v)) (z : W.D) : P z := by
  obtain ⟨w,rfl⟩ := W.fragment.π_surjective z
  change P (W.π w)
  induction w using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using h0
  | tmul l r' =>
    obtain ⟨x,rfl⟩ := Y.bijL.2 l
    obtain ⟨y,rfl⟩ := Y.bijR.2 r'
    exact hp _ _
  | add v w h g => rw [map_add];exact ha _ _ h g

def Simple (z : W.D) : Prop := ∃ (p : S) (q y t : r.anti),
  z = Y.br p 1 + Y.br 1 q.val + Y.br r.a y.val + Y.br r.b t.val

theorem two (x y : S) : Y.Simple (Y.br x y) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := r.split.surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := r.split.surjective y
  obtain ⟨a,b,h⟩ := r.generators v
  refine ⟨c.val * (u.val+v.val),u • d,a • d,b • d,?_⟩
  change Y.br _ _ =
    Y.br _ 1 + Y.br 1 (u.val*d.val) + Y.br r.a (a.val*d.val) + Y.br r.b (b.val*d.val)
  have e : v.val=a.val*r.a + b.val*r.b := (congrArg Subtype.val h).symm
  rw [r.split_apply,r.split_apply,Y.brR,Y.bal _ _ c,mul_one,
    Y.brL u.val _ d.val,←Y.bal _ _ u,mul_one,e,Y.brL (a.val*r.a) _ d.val,Y.bal _ d.val a,Y.bal _ d.val b]
  abel

theorem simple (z : W.D) : Y.Simple z := by
  refine Y.span Y.Simple ?_ Y.two ?_ z
  · refine ⟨0,0,0,0,?_⟩
    change (0:W.D)=Y.br 0 1+Y.br 1 0+Y.br r.a 0+Y.br r.b 0
    rw [Y.br0,Y.brz,Y.brz,Y.brz,add_zero,add_zero,add_zero]
  · rintro _ _ ⟨p,q,y,t,rfl⟩ ⟨p',q',y',t',rfl⟩
    refine ⟨p+p',q+q',y+y',t+t',?_⟩
    change _ = Y.br (p+p') 1+Y.br 1 (q.val+q'.val)+Y.br r.a (y.val+y'.val)+Y.br r.b (t.val+t'.val)
    rw [Y.brL,Y.brR,Y.brR,Y.brR]
    abel

#print axioms bal
#print axioms simple
#print axioms boundary_pair
end Auslander
end HigherReconstruction.ResidueDual.Node
