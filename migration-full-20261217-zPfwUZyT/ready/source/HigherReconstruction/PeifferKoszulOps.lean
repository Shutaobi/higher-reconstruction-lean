import HigherReconstruction.PeifferSkewTransfer

/-! # Three commuting operators: ordinary Koszul complex, with signs
The hypotheses are precisely regularity of X, of Y on coker X, and of Z
on the quotient by X,Y. No assertion of exactness is an input. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A F : Type u} [Ring A] [AddCommGroup F] [Module A F]

structure RegularOps (A F : Type u) [Ring A] [AddCommGroup F] [Module A F] where
  x : F →ₗ[A] F
  y : F →ₗ[A] F
  z : F →ₗ[A] F
  xy : ∀ a, x (y a) = y (x a)
  xz : ∀ a, x (z a) = z (x a)
  yz : ∀ a, y (z a) = z (y a)
  inj : Function.Injective x
  step : ∀ a b, x a = y b → ∃ c, b = x c
  last : ∀ a b c, x a + y b = z c → ∃ d e, c = x d + y e

namespace RegularOps
variable (d : RegularOps A F)
abbrev Three (F : Type u) := F × F × F

def first : Three F →ₗ[A] F where
  toFun p := d.x p.1 + d.y p.2.1 + d.z p.2.2
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add]; abel
  map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,RingHom.id_apply]

def second : Three F →ₗ[A] Three F where
  toFun p := (-(d.y p.1 + d.z p.2.1), d.x p.1 - d.z p.2.2, d.x p.2.1 + d.y p.2.2)
  map_add' := by
    intros
    ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;> abel
  map_smul' := by
    intros
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,smul_sub,smul_neg,RingHom.id_apply]

def third : F →ₗ[A] Three F where
  toFun a := (d.z a, -d.y a, d.x a)
  map_add' := by intros; ext <;> simp [add_comm]
  map_smul' := by intros; ext <;> simp

theorem relation (a b : F) (h : d.x a + d.y b = 0) :
    ∃ t, a = -d.y t ∧ b = d.x t := by
  obtain ⟨t,ht⟩ := d.step (-a) b (by rw [map_neg,neg_eq_iff_add_eq_zero];exact h)
  refine ⟨t,d.inj ?_,ht⟩
  rw [map_neg,d.xy,←ht]
  exact eq_neg_of_add_eq_zero_left h

theorem first_exact (p : Three F) : d.first p = 0 ↔ ∃ q, d.second q = p := by
  rcases p with ⟨a,b,c⟩
  change d.x a + d.y b + d.z c = 0 ↔ _
  constructor
  · intro h
    obtain ⟨u,v,hc⟩ := d.last (-a) (-b) c (by
      rw [map_neg,map_neg,←neg_add,neg_eq_iff_add_eq_zero]
      exact h)
    have h' : d.x (a+d.z u) + d.y (b+d.z v) = 0 := by
      rw [map_add,map_add,d.xz,d.yz,add_add_add_comm,←map_add,←hc,h]
    obtain ⟨t,ha,hb⟩ := d.relation _ _ h'
    refine ⟨(t,u,v),?_⟩
    change (-(d.y t+d.z u),d.x t-d.z v,d.x u+d.y v) = (a,b,c)
    rw [←hb,←hc,neg_add,←ha]
    exact Prod.ext (by dsimp; abel) (Prod.ext (by dsimp; abel) rfl)
  · rintro ⟨⟨t,u,v⟩,g⟩
    change d.first (a,b,c) = 0
    rw [←g]
    change d.x (-(d.y t+d.z u)) + d.y (d.x t-d.z v) + d.z (d.x u+d.y v) = 0
    rw [map_neg,map_add,map_sub,map_add,d.xy,d.xz,d.yz]
    abel

theorem second_exact (p : Three F) : d.second p = 0 ↔ ∃ t, d.third t = p := by
  rcases p with ⟨a,b,c⟩
  change (-(d.y a+d.z b),d.x a-d.z c,d.x b+d.y c) = ((0:F),0,0) ↔ _
  constructor
  · intro h
    obtain ⟨t,hb,hc⟩ := d.relation b c (Prod.mk.inj (Prod.mk.inj h).2).2
    obtain hax := sub_eq_zero.mp (Prod.mk.inj (Prod.mk.inj h).2).1
    rw [hc,←d.xz] at hax
    exact ⟨t,Prod.ext (d.inj hax).symm (Prod.ext hb.symm hc.symm)⟩
  · rintro ⟨t,h⟩
    change d.second (a,b,c) = 0
    rw [←h]
    change (-(d.y (d.z t)+d.z (-d.y t)),d.x (d.z t)-d.z (d.x t),
      d.x (-d.y t)+d.y (d.x t)) = ((0:F),0,0)
    simp only [map_neg,d.xy,d.xz,d.yz,add_neg_cancel,neg_add_cancel,sub_self,neg_zero]

theorem third_injective : Function.Injective d.third :=
  fun _ _ h => d.inj (congrArg (fun p => p.2.2) h)

#print axioms first_exact
#print axioms second_exact
#print axioms third_injective
end RegularOps
end HigherReconstruction.FiniteQuotient
