import HigherReconstruction.PaperJoins.Sec051GenericGivenPhiRawActionAndDualForwardPoints
set_option autoImplicit false
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u

-- Infer the two concrete points from the already proved actual forward
-- square, not the surrounding source/target operators (which can be
-- very expensive dependent maps). Use the exact named dual read.
theorem givenPhiDualReadFromForwardPointEquality51 {X Y K : Type u}
    (e : X → Y) (w : X → K) (d : Y → K)
    (hd : ∀ x, d (e x) = w x)
    {p : X} {q : Y} (h : e p = q) : w p = d q :=
  (hd p).symm.trans (congrArg d h)

-- The forward point formulation is equivalent to full dual naturality
-- at EVERY target point, because the specified e is surjective.
theorem givenPhiFullDualOfForwardScalarPoints51 {k X Y : Type u} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : X ≃ₗ[k] Y) (d : (X →ₗ[k] k) ≃ₗ[k] (Y →ₗ[k] k))
    (u : Module.End k X) (v : Module.End k Y)
    (hd : ∀ w x, d w (e x) = w x)
    (h : ∀ w x, w (u x) = d w (v (e x)))
    (w : X →ₗ[k] k) (y : Y) :
    d (w.comp u) y = ((d w).comp v) y := by
  obtain ⟨x,rfl⟩ := e.surjective y
  calc
    _ = (w.comp u) x := hd (w.comp u) x
    _ = w (u x) := rfl
    _ = d w (v (e x)) := h w x
    _ = _ := rfl

#print axioms givenPhiDualReadFromForwardPointEquality51
#print axioms givenPhiFullDualOfForwardScalarPoints51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
