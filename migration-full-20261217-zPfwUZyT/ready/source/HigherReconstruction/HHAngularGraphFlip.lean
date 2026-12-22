import HigherReconstruction.HHAngularGraphGridExtension
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)
variable {n W : ℕ} {R : Grid.Table P}

open Expansion
namespace Regular

theorem permute (g : Regular P R) (h : PolyFlip R)
    (js ks : List (Key I)) (i j : Key I) :
    R (js ++ i::j::ks) = Weight.χ k ((Grid.deg i-1)*(Grid.deg j-1)) • R (js ++ j::i::ks) := by
  have l := g ((js++i::j::ks).map (key P))
  have r := g ((js++j::i::ks).map (key P))
  have e : tally ((js++j::i::ks).map (key P)) = tally ((js++i::j::ks).map (key P)) := by
    simp only [List.map_append,List.map_cons,tally_append,tally_cons]
    abel
  rw [e] at r
  let p : Var (Expansion.Axis P) → ℤ := fun z =>
    (Grid.deg (readK z (key P i))-1)*(Grid.deg (readK z (key P j))-1)
  have s : Stable p :=
    ((Stable.key (key P i)).sub (Stable.fixed 1)).mul ((Stable.key (key P j)).sub (Stable.fixed 1))
  have c : Scalar (fun z => Weight.χ k (p z)) := by
    simp only [s.chi (k:=k)]
    exact Scalar.fixed _
  have d : ∀ u : Expansion.Axis P → ℕ,
      ∀ x ∈ ((js++i::j::ks).map (key P)).map (readK fun t => (u t:ℤ)),0 ≤ x.r := by
    intro u x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact key_nat u x
  have t := Expansion.check l (r.scale c) (by
    intro u w hw
    have a := d u
    simp only [List.map_append,List.map_cons] at a
    simp only [List.map_append,List.map_cons,Pi.smul_apply,p]
    exact h _ _ _ _ a w hw)
  have m : readK (exps P) ∘ key P = id := funext key_eval
  simpa only [List.map_map,m,List.map_id_fun,id_eq,p,key_eval] using t

theorem flip (g : Regular P R) (h : PolyFlip R) : Grid.Flip W R :=
  fun js ks i j _ => g.permute h js ks i j

theorem dg {hw : 1 < W} {o : Weight.Labels I} (g : Regular P R)
    (cert : Grid.Certified W R) (s : PolyFlip R) (h : PolyTest hw R o) :
    (Grid.series hw cert).DG o :=
  Grid.dg_of_test hw cert (g.flip s) (g.test h)

end Regular
#print axioms Regular.permute
#print axioms Regular.flip
#print axioms Regular.dg
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
