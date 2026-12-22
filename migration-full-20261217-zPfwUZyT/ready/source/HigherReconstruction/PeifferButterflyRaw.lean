import HigherReconstruction.PeifferButterflyCorrect

/-!
# The common raw algebra and its diagonal graph

Both left and right multiplication by graph elements are computed
before passing to the quotient. The same prescribed φ and the same
given unary equivalence occur everywhere, including in the associator.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Butterfly
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k A B Λ Γ U V : Type u} [Field k]
  [Ring A] [Ring B] [Ring Λ] [Ring Γ] [Algebra k A] [Algebra k B] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}

variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b)
  (f : FixedPhi.FirstIso (minimal p s) (minimal q r))

abbrev Raw (A U V : Type u) := A × U × V

def laneX : Raw A U V →ₗ[k] A × U :=
  (LinearMap.fst k A (U × V)).prod ((LinearMap.fst k U V).comp (LinearMap.snd k A (U × V)))

def laneY (φ : A ≃ₐ[k] B) : Raw A U V →ₗ[k] B × V :=
  (φ.toLinearMap.comp (LinearMap.fst k A (U × V))).prod
    ((LinearMap.snd k U V).comp (LinearMap.snd k A (U × V)))

theorem laneX_eq (x : Raw A U V) : laneX (k:=k) x = (x.1,x.2.1) := rfl
theorem laneY_eq (φ : A ≃ₐ[k] B) (x : Raw A U V) : laneY φ x = (φ x.1,x.2.2) := rfl

def inject : (U × V) →ₗ[k] Raw A U V := LinearMap.inr k A (U × V)

def graph : M →ₗ[k] Raw A U V :=
  inject.comp ((ι p).prod ((ι q).comp (Fixed.odd f).toLinearMap))

theorem graph_apply (m : M) : graph p q f m = (0,ι p m,ι q (f.unary.e m)) := rfl

def rawMul : Raw A U V →ₗ[k] Raw A U V →ₗ[k] Raw A U V :=
  LinearMap.mk₂ k (fun x y => (x.1*y.1,mix s (laneX (k:=k) x) (laneX (k:=k) y),
    mix (corrected p q f) (laneY f.h0 x) (laneY f.h0 y)))
    (by intros; simp only [Prod.fst_add,add_mul,map_add,LinearMap.add_apply,Prod.mk_add_mk])
    (by intros; simp only [Prod.smul_fst,smul_mul_assoc,map_smul,LinearMap.smul_apply,
        Prod.smul_mk])
    (by intros; simp only [Prod.fst_add,mul_add,map_add,Prod.mk_add_mk])
    (by intros; simp only [Prod.smul_fst,mul_smul_comm,map_smul,Prod.smul_mk])

theorem raw_apply (x y : Raw A U V) :
    rawMul p q f x y = (x.1*y.1,mix s (laneX (k:=k) x) (laneX (k:=k) y),
      mix (corrected p q f) (laneY f.h0 x) (laneY f.h0 y)) := rfl

theorem laneX_mul (x y : Raw A U V) :
    laneX (k:=k) (rawMul p q f x y) = pair s (laneX (k:=k) x) (laneX (k:=k) y) := rfl

theorem laneY_mul (x y : Raw A U V) :
    laneY f.h0 (rawMul p q f x y) =
      pair (corrected p q f) (laneY f.h0 x) (laneY f.h0 y) :=
  Prod.ext (map_mul f.h0 x.1 y.1) rfl

def e0 : Raw A U V := (1,0,0)

theorem raw_unit_left (x : Raw A U V) : rawMul p q f e0 x = x := by
  have h : laneY (U:=U) (V:=V) f.h0 e0 = (1,0) := Prod.ext (map_one f.h0) rfl
  rw [raw_apply,h,mix_one]
  change (1*x.1,mix s (1,0) (laneX (k:=k) x),x.2.2) = x
  rw [one_mul,mix_one]
  rfl

theorem raw_unit_right (x : Raw A U V) : rawMul p q f x e0 = x := by
  have h : laneY (U:=U) (V:=V) f.h0 e0 = (1,0) := Prod.ext (map_one f.h0) rfl
  rw [raw_apply,h,one_mix]
  change (x.1*1,mix s (laneX (k:=k) x) (1,0),x.2.2) = x
  rw [mul_one,one_mix]
  rfl

omit [SMulCommClass C k M] in
theorem inserted_left (t : X.Choice) (x : A × U) (m : M) :
    mix t x (0,ι p m) = ι p (a.L x.1 m) := by
  rw [mix_left,feed_apply,map_add,AddMonoidHom.add_apply,ι_left p t,
    X.peiffer,kernel_ι,map_zero,AddMonoidHom.zero_apply,add_zero]

omit [SMulCommClass C k M] in
theorem inserted_right (t : X.Choice) (x : A × U) (m : M) :
    mix t (0,ι p m) x = ι p (a.R m x.1) := by
  rw [mix_right,feed_apply,map_add,AddMonoidHom.add_apply,ι_right p t,
    ← X.peiffer,kernel_ι,map_zero,AddMonoidHom.zero_apply,add_zero]

theorem graph_left (x : Raw A U V) (m : M) :
    rawMul p q f x (graph p q f m) = graph p q f (a.L x.1 m) := by
  have h : laneY f.h0 (graph p q f m) = (0,ι q (f.unary.e m)) := Prod.ext (map_zero f.h0) rfl
  rw [raw_apply,h,inserted_left]
  change (x.1*0,mix s (laneX (k:=k) x) (0,ι p m),ι q (b.L (f.h0 x.1) (f.unary.e m))) = _
  rw [mul_zero,inserted_left,graph_apply]
  exact Prod.ext rfl (Prod.ext rfl (congrArg (ι q) (f.unary.left x.1 m).symm))

theorem graph_right (x : Raw A U V) (m : M) :
    rawMul p q f (graph p q f m) x = graph p q f (a.R m x.1) := by
  have h : laneY f.h0 (graph p q f m) = (0,ι q (f.unary.e m)) := Prod.ext (map_zero f.h0) rfl
  rw [raw_apply,h,inserted_right]
  change (0*x.1,mix s (0,ι p m) (laneX (k:=k) x),ι q (b.R (f.unary.e m) (f.h0 x.1))) = _
  rw [zero_mul,inserted_right,graph_apply]
  exact Prod.ext rfl (Prod.ext rfl (congrArg (ι q) (f.unary.right m x.1).symm))

theorem graph_associator (x y z : Raw A U V) :
    rawMul p q f x (rawMul p q f y z) - rawMul p q f (rawMul p q f x y) z =
      graph p q f ((p.cycle s).val x.1 y.1 z.1) := by
  rw [raw_apply p q f x (rawMul _ _ _ _ _),raw_apply p q f (rawMul _ _ _ _ _) z,
    laneX_mul,laneX_mul,laneY_mul,laneY_mul,graph_apply]
  apply Prod.ext
  · exact sub_eq_zero.mpr (mul_assoc x.1 y.1 z.1).symm
  · apply Prod.ext
    · exact (associator s (laneX (k:=k) x) (laneX (k:=k) y) (laneX (k:=k) z)).trans (into_gamma p x.1 y.1 z.1).symm
    · exact (associator (corrected p q f) (laneY f.h0 x) (laneY f.h0 y) (laneY f.h0 z)).trans
        (compare_gamma p q f x.1 y.1 z.1)

#print axioms graph_left
#print axioms graph_right
#print axioms graph_associator
end HigherReconstruction.PeifferBar.Butterfly

