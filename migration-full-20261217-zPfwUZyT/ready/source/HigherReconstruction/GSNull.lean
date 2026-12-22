import HigherReconstruction.GSFrame

/-!
# Recover the odd homotopy from an arbitrary finite-free factorization
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000



namespace Frame
variable (U : Frame F M) [Algebra K S]

theorem lift_right (z : F.ZE K) (hfree : ViaFree (U.act z)) :
    ∃ b : (Fin m → S) →ₗ[S] (Fin n → S),
      ∀ v, U.e.p (b (F.d₀ v)) = U.e.p (z.val.1 v) := by
  obtain ⟨P,rP,mP,free,finite,a,g,ag⟩ := hfree
  obtain ⟨l,hl⟩ := U.dual.right.proj U.dual.dual_right a
  have hj (x : M) : l (U.dual.j x) = a x := hl x
  obtain ⟨b,hb⟩ := Module.projective_lifting_property U.e.p
      (((g.comp l).restrictScalars S).comp (h.reduced m)) U.e.onto
  have hb' (v) : U.e.p (b v) = g (l (h.reduced m v)) := LinearMap.congr_fun hb v
  refine ⟨b,fun v => ?_⟩
  have j := U.dual.jp v
  change U.dual.j (U.e.p v) = h.reduced m (F.d₀ v) at j
  rw [hb',←j,hj,ag,U.act_on]

theorem homotopy (z : F.ZE K) (hfree : ViaFree (U.act z)) :
    ∃ y : MF.U S m n, F.d y = z.val := by
  obtain ⟨b,hb⟩ := U.lift_right z hfree
  obtain ⟨a,ha⟩ := U.e.factor (z.val.1 - b.comp F.d₀) (fun v => by
    rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hb,sub_self])
  have h₀ (v) : F.d₁ (a v) + b (F.d₀ v) = z.val.1 v := by
    rw [U.first,ha,LinearMap.sub_apply,LinearMap.comp_apply,sub_add_cancel]
  have h₁ (x) : F.d₀ (b x) + a (F.d₁ x) = z.val.2 x := by
    apply F.d₁_inj h.reg
    rw [map_add,F.d₁₀,commute,←h₀,F.d₀₁,map_smul,add_comm]
  exact ⟨(a,b),Prod.ext (LinearMap.ext h₀) (LinearMap.ext h₁)⟩

#print axioms lift_right
#print axioms homotopy

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

