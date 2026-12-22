import HigherReconstruction.PeifferBarForward

/-!
# The pre-associative algebra before taking the graph quotient

A chosen pair of lifts gives a bilinear operation on A ⊕ D. It is
unital but is not asserted to be associative: right parenthesization
minus left parenthesization is precisely the Peiffer cocycle.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Butterfly
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k A B Λ Γ U V : Type u} [Field k]
  [Ring A] [Ring B] [Ring Λ] [Ring Γ] [Algebra k A] [Algebra k B] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}

variable (s : X.Choice)

def feed : A × U →ₗ[k] Λ :=
  s.σ.comp (LinearMap.fst k A U) + X.bd.comp (LinearMap.snd k A U)

theorem feed_apply (x : A × U) : feed s x = s.σ x.1 + X.bd x.2 := rfl

def mix : A × U →ₗ[k] A × U →ₗ[k] U :=
  LinearMap.mk₂ k
    (fun x y => s.v x.1 y.1 + X.act.L (feed s x) y.2 + X.act.R (s.σ y.1) x.2)
    (by
      intro x y z
      simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,AddMonoidHom.add_apply]
      abel)
    (by
      intro c x y
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,
        X.smul_L,X.R_smul,smul_add])
    (by
      intro x y z
      simp only [Prod.fst_add,Prod.snd_add,map_add,AddMonoidHom.add_apply]
      abel)
    (by
      intro c x y
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,X.L_smul,X.smul_R,smul_add])

theorem mix_apply (x y : A × U) :
    mix s x y = s.v x.1 y.1 + X.act.L (feed s x) y.2 + X.act.R (s.σ y.1) x.2 := rfl

theorem mix_alt (x y : A × U) :
    mix s x y = s.v x.1 y.1 + X.act.L (s.σ x.1) y.2 + X.act.R (feed s y) x.2 := by
  simp only [mix_apply,feed_apply,map_add,AddMonoidHom.add_apply,X.peiffer]
  abel

def pair (x y : A × U) : A × U := (x.1*y.1,mix s x y)

theorem feed_pair (x y : A × U) : feed s (pair s x y) = feed s x * feed s y := by
  simp only [pair,feed_apply,mix_apply,map_add,AddMonoidHom.add_apply,s.defect,X.left,X.right,add_mul,mul_add]
  abel

theorem quotient_feed (x : A × U) : X.q (feed s x) = x.1 := by
  rw [feed_apply,map_add,s.lift,(X.exactAt _).mpr ⟨_,rfl⟩,add_zero]

theorem section_one : feed s (1,0) = 1 := by rw [feed_apply,s.unital,map_zero,add_zero]

theorem mix_one (x : A × U) : mix s (1,0) x = x.2 := by
  rw [mix_apply,section_one]
  simp [s.normL,X.leftOne]

theorem one_mix (x : A × U) : mix s x (1,0) = x.2 := by
  simp [mix_apply,s.normR,s.unital,X.rightOne]

theorem mix_left (x : A × U) (u : U) :
    mix s x (0,u) = X.act.L (feed s x) u := by simp [mix_apply]

theorem mix_right (x : A × U) (u : U) :
    mix s (0,u) x = X.act.R (feed s x) u := by simp [mix_alt]

theorem associator (x y z : A × U) :
    mix s x (pair s y z) - mix s (pair s x y) z =
      gamma X.act s.σ (fun i j => s.v i j) x.1 y.1 z.1 := by
  rw [mix_apply,mix_apply s (pair s x y),feed_pair]
  simp only [pair,mix_apply,gamma,map_add,X.act.ll,X.act.lr,X.act.rr]
  have extra : X.act.L (feed s x) (s.v y.1 z.1) =
      X.act.L (s.σ x.1) (s.v y.1 z.1) + X.act.R (s.σ y.1 * s.σ z.1) x.2 -
        X.act.R (s.σ (y.1*z.1)) x.2 := by
    rw [feed_apply,map_add,AddMonoidHom.add_apply,X.peiffer,s.defect,map_sub,
      AddMonoidHom.sub_apply]
    abel
  rw [extra]
  abel

#print axioms feed_pair
#print axioms associator
end HigherReconstruction.PeifferBar.Butterfly

