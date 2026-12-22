import HigherReconstruction.HHBarUnfoldIso
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-!
## Unmarked bar isomorphisms

Internal degree and the bar equation, with no period or Clifford compatibility.
This interface is also legitimate when the middle model is supplied in word
coordinates rather than by a Taylor array.
-/

structure Route (g : A → ℤ) (h : B → ℤ)
    (m : List A → Letters k A) (r : List B → Letters k B) where
  e : Words k A ≃ₗ[k] Words k B
  coal : Coal e.toLinearMap
  unit : e 1 = 1
  grade : ∀ j, (project h j).comp e.toLinearMap = e.toLinearMap.comp (project g j)
  chain : e.toLinearMap.comp (insertionBar g m) = (insertionBar h r).comp e.toLinearMap

namespace Route
variable {t : C → ℤ} {m : List A → Letters k A} {r : List B → Letters k B}
    {s : List C → Letters k C} (F : Route g h m r)

def ofArray (f : List A → Letters k B) (hf : Graded g h f)
    (iso : Function.Bijective (unary f))
    (comm : (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f)) :
    Route g h m r where
  e := inverseIso f (LinearEquiv.ofBijective _ iso) (fun x => (unary_single _ x).symm)
  coal := expand_is_coalgebra _
  unit := expand_empty _
  grade := expand_commutes_project _ _ _ hf
  chain := comm

def trans (G : Route h t r s) : Route g t m s where
  e := F.e.trans G.e
  coal := F.coal.comp G.coal
  unit := by rw [LinearEquiv.trans_apply, F.unit, G.unit]
  grade j := by
    change (project t j).comp (G.e.toLinearMap.comp F.e.toLinearMap) =
      (G.e.toLinearMap.comp F.e.toLinearMap).comp (project g j)
    rw [← LinearMap.comp_assoc, G.grade, LinearMap.comp_assoc, F.grade, LinearMap.comp_assoc]
  chain := by
    change (G.e.toLinearMap.comp F.e.toLinearMap).comp (insertionBar g m) =
      (insertionBar t s).comp (G.e.toLinearMap.comp F.e.toLinearMap)
    rw [LinearMap.comp_assoc, F.chain, ← LinearMap.comp_assoc, G.chain, LinearMap.comp_assoc]

def symm : Route h g r m where
  e := F.e.symm
  coal := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := F.e.surjective y
    change deconcat (F.e.symm (F.e x)) = TensorProduct.map F.e.symm.toLinearMap
      F.e.symm.toLinearMap (deconcat (F.e.toLinearMap x))
    rw [F.e.symm_apply_apply, F.coal.apply, ←LinearMap.comp_apply, ← TensorProduct.map_comp]
    have e : F.e.symm.toLinearMap.comp F.e.toLinearMap = LinearMap.id :=
      LinearMap.ext F.e.symm_apply_apply
    rw [e, TensorProduct.map_id, LinearMap.id_apply]
  unit := by rw [← F.unit, F.e.symm_apply_apply]
  grade j := by
    apply LinearMap.ext
    intro y
    apply F.e.injective
    change F.e (project g j (F.e.symm y)) = F.e (F.e.symm (project h j y))
    have e : F.e (project g j (F.e.symm y)) = project h j (F.e (F.e.symm y)) :=
      (LinearMap.congr_fun (F.grade j) (F.e.symm y)).symm
    rw [e, F.e.apply_symm_apply, F.e.apply_symm_apply]
  chain := by
    apply LinearMap.ext
    intro y
    apply F.e.injective
    change F.e (F.e.symm (insertionBar h r y)) = F.e (insertionBar g m (F.e.symm y))
    have e : F.e (insertionBar g m (F.e.symm y)) = insertionBar h r (F.e (F.e.symm y)) :=
      LinearMap.congr_fun F.chain (F.e.symm y)
    rw [e, F.e.apply_symm_apply, F.e.apply_symm_apply]

end Route

#print axioms Route.trans
#print axioms Route.symm
end HigherReconstruction.Characteristic.Unfold
