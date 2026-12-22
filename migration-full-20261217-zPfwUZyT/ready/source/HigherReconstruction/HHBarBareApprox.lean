import HigherReconstruction.HHBarBareError
import HigherReconstruction.HHBarCoherent

/-!
# §4: simultaneous repair of the twisting and gauge defects

The only input involving X is F : X→Y, an arbitrary strict dg
quasi-isomorphism. X and Y may have positive terms. Corrections at
the first open arity solve both equations, while vanishing on every
word containing a unit.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {N : Model k I R} {D : Model k J S}
  {X Y Z : AlgebraDG k}


structure Approx (X Y : AlgebraDG k) (N : Model k I R) where
  B : Words k I →ₗ[k] X.T
  K : Words k I →ₗ[k] Y.T
  u : Unital N.u B
  g : Weight X N.g 1 B
  z : K (word []) = 0
  kg : Weight Y N.g 0 K
  kh : Kills N.u K

namespace Approx
variable {A₀ : Words k I →ₗ[k] Y.T} (m : N.d₁ = 0) (ta : Taylor N Y.W Y.d A₀)
  (F : Edge X Y) (a : Approx X Y N)


def coord (w : List I) : X.T × Y.T := (a.B (word w),a.K (word w))

abbrev pushed := F.f.alg.toLinearMap.comp a.B

abbrev gap (A₀ : Words k I →ₗ[k] Y.T) := residual N Y.d A₀ (a.pushed F) a.K

def Good (A₀ : Words k I →ₗ[k] Y.T) (n : ℕ) : Prop :=
  Fil (n+1) (flaw X N a.B) ∧ Fil (n+1) (a.gap F A₀)

theorem push_grade : Weight Y N.g 1 (a.pushed F) := fun w => F.f.grade (a.g w)

theorem push_unit : Unital N.u (a.pushed F) where
  nil := by rw [pushed,LinearMap.comp_apply,a.u.nil,map_zero]
  unit := by rw [pushed,LinearMap.comp_apply,a.u.unit,AlgHom.toLinearMap_apply,map_one]
  higher w hw len := by rw [pushed,LinearMap.comp_apply,a.u.higher w hw len,map_zero]

include ta in
theorem gap_grade : Weight Y N.g 1 (a.gap F A₀) :=
  weight_residual Y _ _ _ N ta.grade (a.push_grade F) a.kg

include ta in
theorem gap_kills : Kills N.u (a.gap F A₀) :=
  residual_kills _ ⟨ta.empty,ta.unit,ta.strict⟩ (a.push_unit F) a.kh

include m ta in
theorem gap_cycle (w : List I) (vr : Fil w.length (flaw X N a.B))
    (vl : Fil w.length (a.gap F A₀)) :
    Y.d (a.gap F A₀ (word w)) = -F.f.alg (flaw X N a.B (word w)) := by
  have vc : Fil w.length (F.f.alg.toLinearMap.comp (flaw X N a.B)) := by
    intro v hv
    rw [LinearMap.comp_apply,vr v hv,map_zero]
  exact top_bianchi m ta.chain (push_flaw F N a.B) (a.push_grade F)
    a.kg ta.empty (a.push_unit F).nil a.z w vl vc

include m ta in
theorem correction {n : ℕ} (v : a.Good F A₀ n) (w : List I) :
    ∃ (x : X.T) (y : Y.T), x ∈ X.W (degree N.g w+1) ∧ y ∈ Y.W (degree N.g w) ∧
      (N.u ∈ w → x = 0 ∧ y = 0) ∧ (w.length ≠ n+1 → x = 0 ∧ y = 0) ∧
      (w.length ≤ n+1 → X.d x = flaw X N a.B (word w) ∧
        a.gap F A₀ (word w) + F.f.alg x = Y.d y) := by
  by_cases eq : w.length = n+1
  · by_cases hu : N.u ∈ w
    · refine ⟨0,0,Submodule.zero_mem _,Submodule.zero_mem _,by simp,by simp,?_⟩
      intro _
      rw [flaw_kills a.u m w hu,a.gap_kills ta F w hu,map_zero,map_zero,map_zero,zero_add]
      exact ⟨rfl,rfl⟩
    have r := v.1.mono (le_of_eq eq)
    have l := v.2.mono (le_of_eq eq)
    obtain ⟨x,y,gx,gy,e,s⟩ := cone_repair F (weight_flaw a.g w) (a.gap_grade ta F w)
      (flaw_cycle m a.g a.u.nil w r) (a.gap_cycle m ta F w r l)
    exact ⟨x,y,gx,gy,fun h => (hu h).elim,fun h => (h eq).elim,fun _ => ⟨e,s⟩⟩
  refine ⟨0,0,Submodule.zero_mem _,Submodule.zero_mem _,by simp,by simp,?_⟩
  intro le
  rw [map_zero,map_zero,map_zero,v.1 w (by omega),v.2 w (by omega),zero_add]
  exact ⟨rfl,rfl⟩

#print axioms gap_cycle
#print axioms correction
end Approx
end HigherReconstruction.HHPrimitive.COS.Back

