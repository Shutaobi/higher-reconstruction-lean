import HigherReconstruction.DiagonalDualAsHom
import HigherReconstruction.DiagonalDualCocone

/-!
# The comparison in the fixed K-injective model and its finite stages

All arrows are actual ones. The map at Δ is application of Φ, followed
by the resolution unit η. The arrows at Δᵣ and the restrictions use the
same unit. Naturality is checked on arbitrary degrees, not only cycles.
-/

namespace HigherReconstruction.DiagonalComparison
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalEnd DiagonalCurved DiagonalRight DiagonalResidue DiagonalMixed
open DiagonalDualProbe DiagonalEnriched DiagonalTower DiagonalHom
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)

abbrev point := DiagonalPoint.probe hb
abbrev L := alg (point hb)
abbrev evaluated := DiagonalEnriched.phi (point hb) (deltaProbe F)
abbrev levels : Diagram (evaluated hb) :=
  diagram (point hb) (deltaProbe F) (fun i : I ⊕ I => X i) (axes I)

variable (R : Resolution (evaluated hb))

abbrev derived := maps (evaluated hb) R.J

def rho : Chain (endComplex F) (derived hb R) :=
  (yoneda (point hb) (deltaProbe F) (deltaR F) R.unit).comp (asEnd F)

def leg (r : ℕ) : Chain ((homTower F).stage r) (((levels hb).inverse R.J).stage r) :=
  (yoneda (point hb) (deltaRProbe F r) (deltaR F) R.unit).comp (asHom F r)

theorem rho_apply (n : ℤ) (x : (endComplex F).X n) (P : (L hb).Obj)
    {q t : ℤ} (e : n+q=t) (g : ((evaluated hb).c P).X q) :
    ((rho hb R).app n x).val P q t ⟨e⟩ g =
      (R.unit.atObj P).app t
        ((deltaR F).act (X := point hb) (Y := deltaProbe F) n q t e g ((asEnd F).app n x)) :=
  rfl

theorem up_square (r : ℕ) (n : ℤ) (x : ((homTower F).stage (r+1)).X n) :
    (((levels hb).inverse R.J).down r).app n ((leg hb R (r+1)).app n x) =
      (leg hb R r).app n (((homTower F).down r).app n x) := by
  apply graded_ext
  intro P q t e g
  apply congrArg ((R.unit.atObj P).app t)
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change x.val (up k I (g.val z)) =
    (((homTower F).down r).app n x).val (g.val z)
  rw [hom_transition]
  rfl

theorem unit_square (r : ℕ) (n : ℤ) (x : (endComplex F).X n) :
    (leg hb R r).app n (((precompose F).leg r).app n x) =
      (((levels hb).restriction R.J).leg r).app n ((rho hb R).app n x) := by
  apply graded_ext
  intro P q t e g
  apply congrArg ((R.unit.atObj P).app t)
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change (((precompose F).leg r).app n x).val (g.val z) = x.val (aug k I (g.val z))
  rw [hom_unit]
  rfl

def comparison : Ladder (homTower F) ((levels hb).inverse R.J) where
  leg := leg hb R
  comm := up_square hb R

def strict_square :
    Homotopy ((comparison hb R).holim.comp (precompose F).toHolim)
      (((levels hb).restriction R.J).toHolim.comp (reindex (rho hb R))) := by
  apply Homotopy.strict
  intro n x
  apply Prod.ext
  · exact funext fun r => unit_square hb R r (n+1) x
  · exact map_zero ((comparison hb R).product.app n)

#print axioms rho_apply
#print axioms up_square
#print axioms unit_square
#print axioms strict_square
end
end HigherReconstruction.DiagonalComparison
