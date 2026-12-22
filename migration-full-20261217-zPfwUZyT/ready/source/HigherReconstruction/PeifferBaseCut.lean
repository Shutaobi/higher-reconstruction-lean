import HigherReconstruction.PeifferPerfectPath

/-! # Applying the finite-End restriction to the full reconstructed enhancement
In the NCCR case this avoids any identification of a chosen MCM
representative with the distinguished object on the other side.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HHPrimitive.COS
universe u v
variable {k : Type u} [Field k]


variable {R S : ℕ → Type u}
  [∀ n, CommRing (R n)] [∀ n, CommRing (S n)]
  [∀ n, Algebra k (R n)] [∀ n, Algebra k (S n)]
  [IsNoetherianRing (R 0)] [IsLocalRing (R 0)]
  [IsNoetherianRing (S 0)] [IsLocalRing (S 0)]
  {s t : Spine.Split}


variable {X Y : World.{u,v} k} {κ : X.O} {κ' : Y.O}
  {ρ : Rep k (R 0) X.O} {ρ' : Rep k (S 0) Y.O}

theorem base_cut
    (r : Function.Surjective (algebraMap k ((R 0) ⧸ IsLocalRing.maximalIdeal (R 0))))
    (r' : Function.Surjective (algebraMap k ((S 0) ⧸ IsLocalRing.maximalIdeal (S 0))))
    (g : ρ.Geometry X.G κ) (g' : ρ'.Geometry Y.G κ')
    (two : DG.SectionTwo R S s t X.B Y.B κ κ')
    (dim : s.dim = t.dim) (p : Nonempty (Path X Y)) :
    Nonempty (Path (X.B.full (X.G.thickOf κ)).world (Y.B.full (Y.G.thickOf κ')).world) ∧
      Nonempty (R 0 ≃ₐ[k] S 0) := by
  haveI : Module.Finite k ((R 0) ⧸ IsLocalRing.maximalIdeal (R 0)) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) r
  haveI : Module.Finite k ((S 0) ⧸ IsLocalRing.maximalIdeal (S 0)) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) r'
  let c := two.classify g g'
  obtain ⟨z⟩ := p
  have w := c.cut.cut z
  exact ⟨w,Spine.fixed_dimension c dim w⟩

#print axioms base_cut
end HigherReconstruction.Periodic.Cat

