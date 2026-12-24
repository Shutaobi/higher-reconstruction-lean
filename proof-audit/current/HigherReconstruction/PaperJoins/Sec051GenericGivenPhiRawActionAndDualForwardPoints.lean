import HigherReconstruction.PaperJoins.Sec051GenericGivenPhiFullDualPointSandwich
set_option autoImplicit false
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u

-- Forward square on raw functions only. This is the same content of the
-- previously checked generic dual theorem, without simultaneously
-- elaborating any of its linear-equivalence coercions.
theorem givenPhiRawActionSquareAt51 {X X' Y Y' : Type u}
    (e : X → X') (r : X → Y) (s : X' → Y') (q : Y → Y')
    (u : X → X) (v : X' → X') (a : Y → Y) (b : Y' → Y')
    (hs : Function.Injective s)
    (hgiven : ∀ x, s (e x) = q (r x))
    (hA : ∀ x, r (u x) = a (r x))
    (hB : ∀ y, s (v y) = b (s y))
    (hq : ∀ x, q (a x) = b (q x))
    (x : X) : e (u x) = v (e x) := by
  apply hs
  calc
    _ = q (r (u x)) := hgiven (u x)
    _ = q (a (r x)) := congrArg q (hA x)
    _ = b (q (r x)) := hq (r x)
    _ = b (s (e x)) := congrArg b (hgiven x).symm
    _ = _ := (hB (e x)).symm

-- Only the already checked forward evaluation law, actual precomposition
-- evaluations, and forward native action square are used. The dual map
-- is the specified actual map d, not reconstructed by inference.
theorem givenPhiDualViaForwardPoints51 {X X' V V' K : Type u}
    (e : X → X') (back : X' → X)
    (hback : ∀ y, e (back y) = y)
    (u : X → X) (v : X' → X')
    (d : V → V')
    (ev : V → X → K) (ev' : V' → X' → K)
    (actA : V → V) (actB : V' → V')
    (hA : ∀ w x, ev (actA w) x = ev w (u x))
    (hB : ∀ w y, ev' (actB w) y = ev' w (v y))
    (hD : ∀ w x, ev' (d w) (e x) = ev w x)
    (hSquare : ∀ x, e (u x) = v (e x))
    (w : V) (y : X') :
    ev' (d (actA w)) y = ev' (actB (d w)) y := by
  let x := back y
  have hy : e x = y := hback y
  calc
    _ = ev' (d (actA w)) (e x) := congrArg (ev' (d (actA w))) hy.symm
    _ = ev (actA w) x := hD (actA w) x
    _ = ev w (u x) := hA w x
    _ = ev' (d w) (e (u x)) := (hD w (u x)).symm
    _ = ev' (d w) (v (e x)) := congrArg (ev' (d w)) (hSquare x)
    _ = ev' (actB (d w)) (e x) := (hB (d w) (e x)).symm
    _ = _ := congrArg (ev' (actB (d w))) hy

#print axioms givenPhiRawActionSquareAt51
#print axioms givenPhiDualViaForwardPoints51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
