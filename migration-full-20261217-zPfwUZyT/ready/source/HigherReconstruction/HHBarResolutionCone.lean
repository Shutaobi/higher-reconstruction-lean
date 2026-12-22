import HigherReconstruction.HHBarKResolution

/-!
# §4: actual acyclic mapping cone of a resolution

In degree i this is Sᶦ × Xⁱ⁺¹, where S has zero differential and is
concentrated in degree zero. The differential is (s,x) ↦ (ε x,−d x).
Only the two elementary quasi-isomorphism properties of ε are used to
produce a primitive. No right-Q-linear contracting homotopy is assumed.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


namespace Resolution
variable (D : Resolution P U)

noncomputable def coneAction : RightAct k Q (S × D.X) where
  act := {
    toFun q := ((concentrated P U).action.act q).prodMap (D.dg.action.act q)
    map_add' q r := by
      apply LinearMap.ext
      intro z
      simp only [map_add,LinearMap.prodMap_apply,LinearMap.add_apply]
      rfl
    map_smul' a q := by
      apply LinearMap.ext
      intro z
      simp only [map_smul,LinearMap.prodMap_apply,LinearMap.smul_apply,RingHom.id_apply]
      rfl
  }
  one z := Prod.ext ((concentrated P U).action.one z.1) (D.dg.action.one z.2)
  mul q r z := Prod.ext ((concentrated P U).action.mul q r z.1) (D.dg.action.mul q r z.2)

noncomputable def cone : Target P (S × D.X) where
  action := D.coneAction
  δ := (D.ε.comp (LinearMap.snd k S D.X)).prod (-(D.dg.δ.comp (LinearMap.snd k S D.X)))
  weight i := ((concentrated P U).weight i).prod (D.dg.weight (i+1))
  square z := by
    change (D.ε (-D.dg.δ z.2), -D.dg.δ (-D.dg.δ z.2)) = (0,0)
    simp [D.chain,D.dg.square]
  δ_grade i z hz := by
    refine ⟨D.ε_grade hz.2,?_⟩
    exact Submodule.neg_mem _ (D.dg.δ_grade (i+1) z.2 hz.2)
  act_grade i z hz a := by
    refine ⟨(concentrated P U).act_grade i z.1 hz.1 a,?_⟩
    rw [show i+(M.g a + 1)+1=i+1+(M.g a+1) by omega]
    exact D.dg.act_grade (i+1) z.2 hz.2 a
  leibniz i z hz q := by
    apply Prod.ext
    · change D.ε (D.dg.action.act q z.2) =
        U.act (P.π q) (D.ε z.2) + koszulSign k i • U.act (P.π (P.dQ q)) z.1
      rw [D.ε_act,P.π_dQ,map_zero,LinearMap.zero_apply,smul_zero,add_zero]
    · change -D.dg.δ (D.dg.action.act q z.2) =
        D.dg.action.act q (-D.dg.δ z.2) + koszulSign k i • D.dg.action.act (P.dQ q) z.2
      rw [D.dg.leibniz (i+1) _ hz.2,← neg_sign,neg_smul,map_neg]
      abel

theorem cone_δ (z : S × D.X) : D.cone.δ z = (D.ε z.2,-D.dg.δ z.2) := rfl

theorem cone_action (z : S × D.X) (q : Q) :
    D.cone.action.act q z = (U.act (P.π q) z.1,D.dg.action.act q z.2) := rfl

theorem cone_grade (z : S × D.X) (i : ℤ) :
    z ∈ D.cone.weight i ↔ z.1 ∈ (concentrated P U).weight i ∧ z.2 ∈ D.dg.weight (i+1) := Iff.rfl

theorem lift_weight {i : ℤ} {s : S} (hs : s ∈ (concentrated P U).weight i) :
    ∃ x ∈ D.dg.weight i, D.dg.δ x = 0 ∧ D.ε x = s := by
  by_cases e : i=0
  · subst i; exact D.lift s
  · change s ∈ (if i=0 then (⊤:Submodule k S) else ⊥) at hs
    rw [if_neg e,Submodule.mem_bot] at hs
    exact ⟨0,Submodule.zero_mem _,map_zero _,(map_zero _).trans hs.symm⟩

theorem cone_acyclic : D.cone.Acyclic := by
  intro i z hz h
  rw [cone_δ] at h
  obtain ⟨he,hx⟩ := Prod.mk.inj (show (D.ε z.2,-D.dg.δ z.2) = (0,0) from h)
  obtain ⟨y,hy,ey⟩ := D.reflect _ _ ((D.cone_grade _ _).mp hz).2 (neg_eq_zero.mp hx) he
  rw [show i+1-1=i by omega] at hy
  obtain ⟨x,hx,dx,ex⟩ := D.lift_weight (Submodule.add_mem _
    ((D.cone_grade _ _).mp hz).1 (D.ε_grade hy))
  refine ⟨(0,x-y),?_,?_⟩
  · rw [cone_grade,sub_add_cancel]
    exact ⟨Submodule.zero_mem _,Submodule.sub_mem _ hx hy⟩
  · rw [cone_δ]; change (D.ε (x-y),-D.dg.δ (x-y)) = z
    rw [map_sub,map_sub,ex,dx,ey,zero_sub,neg_neg,add_sub_cancel_right]
 
#print axioms cone_acyclic
end Resolution
end HigherReconstruction.HHBarMap

