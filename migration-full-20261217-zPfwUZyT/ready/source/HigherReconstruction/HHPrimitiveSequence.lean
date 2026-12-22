import HigherReconstruction.HHPrimitiveBoundary
import HigherReconstruction.HHLinearComparison

/-!
# §4: the lower complex, its inclusion, and critical evaluation on H

H(p) here means cohomology in degree p+1 in LinearSystem's convention.
The input equation p+1 = −q fixes the signs and the two neighbouring
degrees. In particular p = d−1, q = −d, P is exactly P_{d−2}.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


def low (M : Model k A R) (X : Type u) [AddCommGroup X] [Module k X] (q p : ℤ) :
    Submodule k (cochains k X M.g M.u p) where
  carrier := {z | Below M q z}
  zero_mem' := LinearMap.ext fun _ => rfl
  add_mem' := by
    intro z z' hz hz'
    exact LinearMap.ext fun w => congrArg₂ (· + ·) (LinearMap.congr_fun hz w) (LinearMap.congr_fun hz' w)
  smul_mem' := by
    intro t z hz
    exact LinearMap.ext fun w => congrArg (fun y : X => t • y) (LinearMap.congr_fun hz w)

def lower (M : Model k A R) (D : Actions k R X) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2) :
    LinearSystem k where
  V p := ↥(low M X q p)
  d p := (d M D p).restrict (fun z hz => below_d minimal deep z hz)
  sq p z := Subtype.ext (d_sq M D p z.val)

def incl (M : Model k A R) (D : Actions k R X) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2) :
    (lower M D minimal deep).Hom (linearBar M D) where
  app p := (low M X q p).subtype
  comm _ _ := rfl

theorem incl_injective (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)
    (hp : p < -q) : Function.Injective ((incl M D minimal deep).onH p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ x
  intro hz
  change (LinearMap.range ((linearBar M D).boundary p)).mkQ
      ((incl M D minimal deep).cycles p z) = 0 at hz
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨⟨v,below_early (M := M) v hp⟩,Subtype.ext (Subtype.ext ?_)⟩
  have hv' := congrArg Subtype.val hv
  exact hv'

theorem evOne_sub (z w : cochains k X M.g M.u (-q)) : evOne (z-w) = evOne z - evOne w :=
  LinearMap.ext fun _ => rfl

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  (a₁ : SourceActions M q) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)

def evAt {t : ℤ} (ht : t = -q) :
    LinearMap.ker (d M (actions k R X) t) →ₗ[k] (Top k M.g q →ₗ[Env k R] X) :=
  ht.symm ▸ evalCycles (X := X) a₁ minimal deep

theorem evAt_low {t : ℤ} (ht : t = -q) (z : LinearMap.ker (d M (actions k R X) t)) :
    evAt a₁ minimal deep ht z = 0 ↔ Below M q z.val := by
  subst t
  rw [below_critical]
  exact ⟨fun h => LinearMap.ext fun x => LinearMap.congr_fun h x,
    fun h => LinearMap.ext fun x => LinearMap.congr_fun h x⟩

def onEv (hp : p+1 = -q) :
    (linearBar M (actions k R X)).H p →ₗ[k] (Top k M.g q →ₗ[Env k R] X) :=
  (LinearMap.range ((linearBar M (actions k R X)).boundary p)).liftQ
    (evAt a₁ minimal deep hp) (by
      rintro _ ⟨v,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply (evAt_low _ _ _ _ _).mpr
      exact below_d minimal deep v (below_early (M := M) v (by omega)))

theorem incl_ev_exact (hp : p+1 = -q) :
    LinearMap.range ((incl M (actions k R X) minimal deep).onH p) =
    LinearMap.ker (onEv (X := X) a₁ minimal deep hp) := by
  let D := actions k R X
  ext z
  obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ z
  constructor
  · rintro ⟨x,hx⟩
    rw [← hx]
    obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective _ x
    apply LinearMap.mem_ker.mpr
    change evAt a₁ minimal deep hp ((incl M D minimal deep).cycles p w) = 0
    exact (evAt_low _ _ _ _ _).mpr w.val.property
  · intro h
    have hv : Below M q v.val :=
      (evAt_low a₁ minimal deep hp v).mp (LinearMap.mem_ker.mp h)
    let z : LinearMap.ker ((lower M D minimal deep).d (p+1)) :=
      ⟨⟨v.val,hv⟩,LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp v.property))⟩
    exact ⟨(LinearMap.range ((lower M D minimal deep).boundary p)).mkQ z,rfl⟩

#print axioms incl_injective
#print axioms onEv
#print axioms incl_ev_exact
end HigherReconstruction.HHPrimitive

