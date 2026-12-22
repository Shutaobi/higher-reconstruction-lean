import HigherReconstruction.DiagonalHomLimit
import HigherReconstruction.DiagonalHolimInvariance

/-!
# What remains to connect the computed tower to the dg Yoneda map

This is a conditional interface, not a construction of derived Hom.
The open inputs are the actual comparison maps and their naturality,
the finite-stage Yoneda quasi-isomorphisms from membership in thick(Y),
and the stable Čech restriction quasi-isomorphism. It is not necessary
to assume the desired endomorphism comparison, or a statement on HH.
Agreement of the final square up to cochain homotopy suffices.
-/

namespace HigherReconstruction.DiagonalTower

noncomputable section
universe u v
variable {Λ : Type u} [CommRing Λ]
    {D E F : Cochain.{u,v} Λ} {T U : Tower.{u,v} Λ}

def reindex (f : Chain D E) : Chain (tail D) (tail E) where
  app n := f.app (n+1)
  comm n := f.comm (n+1)

theorem Quasi.of_reindex {f : Chain D E} (hf : Quasi (reindex f)) : Quasi f := by
  constructor
  · intro n
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    exact hf.lift m
  · intro n
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    exact hf.detect m

structure Homotopy (f g : Chain D E) where
  H : ∀ n, D.X (n+1) →ₗ[Λ] E.X n
  eqn : ∀ n x, f.app (n+1) x - g.app (n+1) x =
    E.d n (H n x) + H (n+1) (D.d (n+1) x)

def Homotopy.strict {f g : Chain D E} (h : ∀ n x, f.app n x = g.app n x) : Homotopy f g where
  H _ := 0
  eqn n x := by rw [h,sub_self,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,zero_add]

theorem Quasi.of_homotopy {f g : Chain D E} (hf : Quasi f) (h : Homotopy f g) : Quasi g := by
  have hcycle (n : ℤ) (x : D.X (n+1)) (hx : D.d (n+1) x = 0) :
      f.app (n+1) x = g.app (n+1) x + E.d n (h.H n x) := by
    have he := h.eqn n x
    rw [hx,map_zero,add_zero] at he
    rw [← he,add_sub_cancel]
  constructor
  · intro n y hy
    obtain ⟨x,hx,w,hw⟩ := hf.lift n y hy
    exact ⟨x,hx,h.H n x+w,by rw [map_add, ← add_assoc, ← hcycle n x hx, hw]⟩
  · rintro n x hx ⟨w, hw⟩
    exact hf.detect n x hx ⟨w+h.H n x, by rw [map_add,hw,hcycle n x hx]⟩

theorem comparison_via_tower (a : Aug D T) (ha : Quasi a.toHolim)
    (ρ : Chain D E) (p : Ladder T U) (restriction : Chain (tail E) U.holim)
    (stages : ∀ r, Quasi (p.leg r)) (limit : Quasi restriction)
    (square : Homotopy (p.holim.comp a.toHolim) (restriction.comp (reindex ρ))) : Quasi ρ :=
  Quasi.of_reindex (limit.cancel
    (((p.holim_quasi stages).comp ha).of_homotopy square))

#print axioms comparison_via_tower
end
end HigherReconstruction.DiagonalTower

namespace HigherReconstruction.DiagonalHom
open DiagonalTower FormalDiagonalHessian CompletedDiagonalFormal DiagonalEnd
universe u v

/-- Conditional glue only. In an S₀-linear dg model the intended meanings are:
B = RHom_L(ΦΔ,ΦΔ), Tᵣ = RHom_L(ΦΔᵣ,ΦΔ), ρ = application of Φ,
and restriction = the stable Čech comparison. These identifications,
finite-stage Yoneda, and naturality remain to be supplied independently. -/
theorem conditional_yoneda {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    (F : MvPowerSeries I (Periodic k)) (B : Cochain.{max u v,max u v} (Coeff k I))
    (T : Tower.{max u v,max u v} (Coeff k I))
    (ρ : Chain (endComplex F) B) (yoneda : Ladder (homTower F) T)
    (restriction : Chain (tail B) T.holim)
    (finiteStages : ∀ r, Quasi (yoneda.leg r)) (cech : Quasi restriction)
    (naturality : Homotopy (yoneda.holim.comp (precompose F).toHolim)
      (restriction.comp (reindex ρ))) : Quasi ρ :=
  comparison_via_tower _ (precompose_holim_quasi F) ρ yoneda restriction
    finiteStages cech naturality

#print axioms conditional_yoneda
end HigherReconstruction.DiagonalHom

