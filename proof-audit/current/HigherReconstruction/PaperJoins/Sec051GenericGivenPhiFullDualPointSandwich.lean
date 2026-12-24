import HigherReconstruction.PaperJoins.Sec051OriginalGammaSandwichReadLaw
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u
variable {k X X' Y Y' : Type u} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
    (e : X ≃ₗ[k] X') (r : X → Y) (s : X' → Y') (q : Y → Y')
    (u : Module.End k X) (v : Module.End k X') (a : Y → Y) (b : Y' → Y')

-- No whole higher-dimensional map equality: the actual transported full
-- dual on any λ and EVERY target class, with the specific prescribed e.
theorem givenPhiFullDualPointSandwich51
    (hs : Function.Injective s)
    (hgiven : ∀ x, s (e x) = q (r x))
    (hA : ∀ x, r (u x) = a (r x))
    (hB : ∀ y, s (v y) = b (s y))
    (hq : ∀ x, q (a x) = b (q x))
    (w : X →ₗ[k] k) (y : X') :
    (e.arrowCongr (LinearEquiv.refl k k)) (w.comp u) y =
      ((e.arrowCongr (LinearEquiv.refl k k)) w).comp v y := by
  obtain ⟨x,rfl⟩ := e.surjective y
  have h : e (u x) = v (e x) := by
    apply hs
    calc
      _ = q (r (u x)) := hgiven (u x)
      _ = q (a (r x)) := congrArg q (hA x)
      _ = b (q (r x)) := hq (r x)
      _ = b (s (e x)) := congrArg b (hgiven x).symm
      _ = _ := (hB (e x)).symm
  change w (u (e.symm (e x))) = w (e.symm (v (e x)))
  rw [e.symm_apply_apply,←h,e.symm_apply_apply]

#print axioms givenPhiFullDualPointSandwich51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
