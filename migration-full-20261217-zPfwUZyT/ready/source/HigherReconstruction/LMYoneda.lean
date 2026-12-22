import HigherReconstruction.LMUniversal
/-! The same all-arity family, mapped by the same Yoneda embedding on
every coefficient of every actual suffix. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100


variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N) (a : Fin 4)
    (δ : Mat k A N)

local notation "slot" => L.atSlot a
local notation "Yslot" => Y.obj ∘ objects ∘ L.atSlot a

def yoneda (i j : Fin N) : (M.dg.hom ((Yslot) j) ((Yslot) i)).X 1 :=
  (Y.arrow.f (objects (slot j)) (objects (slot i))).app 1
    (D.vector L a (image P.F δ) i j)

variable (z : Lifted L a P.F D.inc D.g D.raw δ)
include z

theorem yoneda_upper (i j : Fin N) (lt : j ≤ i) : P.yoneda Y L a δ i j = 0 := by
  rw [yoneda,Grid.vector,z.upper _ _ lt,map_zero,map_zero]

theorem yoneda_closed (S : List (Fin N)) (cut : List.IsSuffix S (active L a))
    (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∉ S) :
    P.yoneda Y L a δ i j = 0 := by
  rw [yoneda,Grid.vector,suffix_closed z.typed z.upper S cut i hi j hj,map_zero,map_zero]

theorem yoneda_keep (S : List (Fin N)) (cut : List.IsSuffix S (active L a))
    (i : Fin N) (hi : i ∈ S) (j : Fin N) :
    P.yoneda Y L a (keep S δ) i j = P.yoneda Y L a δ i j := by
  simp only [yoneda,Grid.vector,(z.tails S cut).1,keep,hi,if_true]

theorem yoneda_flat (i j : Fin N) :
    (M.dg.hom ((Yslot) j) ((Yslot) i)).d 1 (P.yoneda Y L a δ i j) +
      (∑ v, M.dg.m (show (1:ℤ)+1=1+1 from rfl) (P.yoneda Y L a δ i v)
        (P.yoneda Y L a δ v j)) = 0 := by
  have r := D.flat L a z.upper z.typed z.grade z.mc i j
  have e := congrArg ((Y.arrow.f (objects (slot j)) (objects (slot i))).app (1+1)) r
  rw [map_add,map_sum,map_zero] at e
  simp only [Y.arrow.mul,← Chain.comm] at e
  exact e

theorem yoneda_tail (i : Fin N) (S : List (Fin N)) (cut : List.IsSuffix (i::S) (active L a))
    (j : Fin N) :
    (M.dg.hom ((Yslot) j) ((Yslot) i)).d 1 (P.yoneda Y L a δ i j) +
      (∑ v, M.dg.m (show (1:ℤ)+1=1+1 from rfl) (P.yoneda Y L a δ i v)
        (P.yoneda Y L a (keep S δ) v j)) = 0 := by
  refine Eq.trans ?_ (P.yoneda_flat Y L a δ z i j)
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ S
  · rw [P.yoneda_keep Y L a δ z S (suffix_drop cut) v hv j]
  · by_cases hv' : v = i
    · subst v
      rw [P.yoneda_upper Y L a δ z i i le_rfl,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
    · rw [P.yoneda_closed Y L a δ z _ cut i (by simp) v (by simp [hv,hv']),
        map_zero,LinearMap.zero_apply,LinearMap.zero_apply]

#print axioms yoneda_flat
#print axioms yoneda_tail
end Whole

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
