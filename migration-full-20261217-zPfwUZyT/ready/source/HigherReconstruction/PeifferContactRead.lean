import HigherReconstruction.PeifferContactFrame
import HigherReconstruction.PeifferContactEquation

/-! # Actual input and output of §3 for arbitrary threefold hypersurfaces

No SectionTwo structure, map of marked periods, compatibility indexed
by a whole path, or preassigned dimensions of ambient disks are used.
The precise unresolved residual implication is exposed by `finish`. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic
universe u
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  {X Y : Cat.World.{u,u+1} k} {i : X.O} {j : Y.O}
  {ρ : Cat.Rep k R X.O} {σ : Cat.Rep k S Y.O}
  {P : PointRecovery.Morita.Hoch.Panels.{u,u,u+1} k}
  (x : Cat.SplitFrame P (E.split M) X i)
  (y : Cat.SplitFrame P (F.split M) Y j)
  (g : ρ.Geometry X.G i) (g' : σ.Geometry Y.G j)
  (roots : HHPrimitive.Block.RootCondition k)

include x y g g' roots

theorem read_full (p : Cat.Path X Y) :
    Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) ∧ E.ReadPoint F M := by
  letI : Module.Finite k (R ⧸ IsLocalRing.maximalIdeal R) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) (target_residue E.coords)
  letI : Module.Finite k (S ⧸ IsLocalRing.maximalIdeal S) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) (target_residue F.coords)
  exact x.full y (sqrt_neg roots) g g' p

theorem read_nested {m : X.O} {n : Y.O}
    (hx : ¬ Module.Free R (ρ.T m)) (hy : ¬ Module.Free S (σ.T n))
    (p : Cat.Path (Cat.closedWorld X m) (Cat.closedWorld Y n)) :
    Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) ∧ E.ReadPoint F M := by
  letI : Module.Finite k (R ⧸ IsLocalRing.maximalIdeal R) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) (target_residue E.coords)
  letI : Module.Finite k (S ⧸ IsLocalRing.maximalIdeal S) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) (target_residue F.coords)
  exact x.nested y (sqrt_neg roots) g g' hx hy p

#print axioms read_full
#print axioms read_nested
end HigherReconstruction.ResidueDual.Node.Chart.Equation

