import HigherReconstruction.PeifferContactRead

/-! A restriction of the given dg path, without a linear residue scalar mark
and without identifying the two objects across that path. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic
universe u

private theorem closedWorld_sameSupport_eq_finite53
    {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    {X : Cat.World.{u,u+1} k} {i : X.O} {ρ : Cat.Rep k R X.O}
    (st : ρ.StableEnd X.G) (ord : ρ.Takahashi X.G)
    (nf : ρ.nf i = {IsLocalRing.maximalIdeal R}) :
    Cat.closedWorld X i = X.finite := by
  have h (z : X.O) : X.G.thickOf i z ↔ X.G.FiniteEnd k z := by
    rw [ord i z, nf, Cat.Rep.finite_support st z]
  exact congrArg (fun t : X.O → Prop => (X.B.full t).world)
    (funext (fun z => propext (h z)))

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option maxRecDepth 6500 in
/-- Read the actual split frames on the finite-End restriction of this very
zigzag. Each support equality is about its original marked object only. -/
theorem read_full_of_same_support53
    {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S]
    (E : Equation k I R) (F : Equation k J S) (m : Morse k)
    {X Y : Cat.World.{u,u+1} k} {i : X.O} {j : Y.O}
    {ρ : Cat.Rep k R X.O} {σ : Cat.Rep k S Y.O}
    {P : PointRecovery.Morita.Hoch.Panels.{u,u,u+1} k}
    (x : Cat.SplitFrame P (E.split m) X i)
    (y : Cat.SplitFrame P (F.split m) Y j)
    (stX : ρ.StableEnd X.G) (ordX : ρ.Takahashi X.G)
    (nfX : ρ.nf i = {IsLocalRing.maximalIdeal R})
    (stY : σ.StableEnd Y.G) (ordY : σ.Takahashi Y.G)
    (nfY : σ.nf j = {IsLocalRing.maximalIdeal S})
    (roots : HHPrimitive.Block.RootCondition k) (route : Cat.Path X Y) :
    Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) ∧
      E.ReadPoint F m := by
  letI : Module.Finite k (R ⧸ IsLocalRing.maximalIdeal R) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) (target_residue E.coords)
  letI : Module.Finite k (S ⧸ IsLocalRing.maximalIdeal S) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) (target_residue F.coords)
  have ex := closedWorld_sameSupport_eq_finite53 (X:=X) (i:=i) (ρ:=ρ) stX ordX nfX
  have ey := closedWorld_sameSupport_eq_finite53 (X:=Y) (i:=j) (ρ:=σ) stY ordY nfY
  let v : Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j) := by
    rw [ex, ey]
    exact route.finite
  exact ⟨⟨v⟩,x.point y (sqrt_neg roots) v⟩

#print axioms read_full_of_same_support53
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
