import HigherReconstruction.PeifferEdge
import HigherReconstruction.PeifferButterflyCore

/-! # Actions on the simultaneous degree −1 module and strict projections -/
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

def parallel {Z : Type u} [AddCommGroup Z]
    (L : Z →+ U →+ U) (R : Z →+ V →+ V) : Z →+ (U × V) →+ (U × V) where
  toFun z := {
    toFun := fun u => (L z u.1, R z u.2)
    map_zero' := Prod.ext (map_zero (L z)) (map_zero (R z))
    map_add' := fun x y => Prod.ext (map_add (L z) x.1 y.1) (map_add (R z) x.2 y.2) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    change (L 0 x.1,R 0 x.2) = 0
    rw [map_zero,map_zero,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply]
    rfl
  map_add' x y := by
    apply AddMonoidHom.ext
    intro u
    change (L (x+y) u.1,R (x+y) u.2) = (L x u.1,R x u.2) + (L y u.1,R y u.2)
    rw [map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply]
    rfl

def action : HigherReconstruction.Actions (Middle p q f) (U × V) where
  L := parallel (X.act.L.comp (evX p q f).toAddMonoidHom)
    (Y.act.L.comp (evY p q f).toAddMonoidHom)
  R := parallel (X.act.R.comp (evX p q f).toAddMonoidHom)
    (Y.act.R.comp (evY p q f).toAddMonoidHom)
  ll x y u := by
    change (X.act.L (evX p q f x) (X.act.L (evX p q f y) u.1),
      Y.act.L (evY p q f x) (Y.act.L (evY p q f y) u.2)) =
      (X.act.L (evX p q f (x*y)) u.1,Y.act.L (evY p q f (x*y)) u.2)
    rw [map_mul (evX p q f),map_mul (evY p q f),X.act.ll,Y.act.ll]
  rr x y u := by
    change (X.act.R (evX p q f y) (X.act.R (evX p q f x) u.1),
      Y.act.R (evY p q f y) (Y.act.R (evY p q f x) u.2)) =
      (X.act.R (evX p q f (x*y)) u.1,Y.act.R (evY p q f (x*y)) u.2)
    rw [map_mul (evX p q f),map_mul (evY p q f),X.act.rr,Y.act.rr]
  lr x y u := Prod.ext (X.act.lr (evX p q f x) (evX p q f y) u.1)
    (Y.act.lr (evY p q f x) (evY p q f y) u.2)

theorem action_L (x : Middle p q f) (u : U × V) :
    (action p q f).L x u = (X.act.L (evX p q f x) u.1,Y.act.L (evY p q f x) u.2) := rfl

theorem action_R (x : Middle p q f) (u : U × V) :
    (action p q f).R x u = (X.act.R (evX p q f x) u.1,Y.act.R (evY p q f x) u.2) := rfl

theorem left (x : Middle p q f) (u : U × V) :
    δ p q f ((action p q f).L x u) = x * δ p q f u := by
  obtain ⟨x,rfl⟩ := mk_surjective p q f x
  rw [δ_mk,δ_mk,mk_mul,raw_apply,action_L,evX_mk,evY_mk]
  have h : laneY (U:=U) f.h0 (0,u) = (0,u.2) := Prod.ext (map_zero f.h0) rfl
  rw [h,mix_left,show laneX (k:=k) (A:=A) (0,u) = ((0:A),u.1) from rfl,mix_left,mul_zero]

theorem right (x : Middle p q f) (u : U × V) :
    δ p q f ((action p q f).R x u) = δ p q f u * x := by
  obtain ⟨x,rfl⟩ := mk_surjective p q f x
  rw [δ_mk,δ_mk,mk_mul,raw_apply,action_R,evX_mk,evY_mk]
  have h : laneY (U:=U) f.h0 (0,u) = (0,u.2) := Prod.ext (map_zero f.h0) rfl
  rw [h,mix_right,show laneX (k:=k) (A:=A) (0,u) = ((0:A),u.1) from rfl,mix_right,zero_mul]

theorem interchange (u v : U × V) :
    (action p q f).L (δ p q f u) v = (action p q f).R (δ p q f v) u := by
  rw [action_L,action_R,evX_δ,evX_δ,evY_δ,evY_δ,X.peiffer,Y.peiffer]

def middle : Extension k A (Middle p q f) (U × V) where
  bd := δ p q f
  q := π p q f
  onto := π_onto p q f
  exactAt := π_exact p q f
  act := action p q f
  leftOne u := by rw [action_L,map_one (evX p q f),map_one (evY p q f),X.leftOne,Y.leftOne]
  rightOne u := by rw [action_R,map_one (evX p q f),map_one (evY p q f),X.rightOne,Y.rightOne]
  L_smul c x u := Prod.ext (X.L_smul c (evX p q f x) u.1) (Y.L_smul c (evY p q f x) u.2)
  R_smul c x u := Prod.ext (X.R_smul c (evX p q f x) u.1) (Y.R_smul c (evY p q f x) u.2)
  smul_L c x u := by rw [action_L,action_L,map_smul (evX p q f),map_smul (evY p q f),X.smul_L,Y.smul_L];rfl
  smul_R c x u := by rw [action_R,action_R,map_smul (evX p q f),map_smul (evY p q f),X.smul_R,Y.smul_R];rfl
  left := left p q f
  right := right p q f
  peiffer := interchange p q f

def first : StrictMap (middle p q f) X where
  even := evX p q f
  odd := LinearMap.fst k U V
  chain u := (evX_δ p q f u).symm
  left _ _ := rfl
  right _ _ := rfl

def second : StrictMap (middle p q f) Y where
  even := evY p q f
  odd := LinearMap.snd k U V
  chain u := (evY_δ p q f u).symm
  left _ _ := rfl
  right _ _ := rfl

theorem first_over : (first p q f).Over AlgEquiv.refl := fun _ => rfl
theorem second_over : (second p q f).Over f.h0 := overY p q f

#print axioms middle
#print axioms first_over
#print axioms second_over
end HigherReconstruction.PeifferBar.Butterfly

