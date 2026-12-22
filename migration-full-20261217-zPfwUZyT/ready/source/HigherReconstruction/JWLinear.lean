import HigherReconstruction.JWTie

/-!
Explicit R-linear comparison: the class of x/tⁿ goes to the nth slot of x.
The inverse and the two actions do not depend on the choice of representatives.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
open ResidueDual ResidueDual.Parameter
universe u
variable {k R D : Type u} [Field k] [CommRing R] [Ring D] [Algebra R D]
  [Algebra (O k) D] {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) D)
  {t : R} (e : algebraMap R D t = parameter k D)
set_option maxHeartbeats 450000
attribute [local instance 5] Cech.base

def extract (k : Type u) [Field k] [Algebra (O k) D] (z : H t D) : Principal k D :=
  slot (k:=k) (rep t D z).choose (rep t D z).choose_spec.choose

include b e in
theorem extract_layer (n : ℕ) (x : D) :
    extract k (layer t D n x) = slot (k:=k) n x :=
  (same b e _ _ _ _).mp (rep t D _).choose_spec.choose_spec

def toPrincipal (b : Module.Basis ι (O k) D) (e : algebraMap R D t = parameter k D) :
    H t D →ₗ[R] Principal k D where
  toFun := extract k
  map_add' z w := by
    obtain ⟨n,x,rfl⟩ := rep t D z
    obtain ⟨m,y,rfl⟩ := rep t D w
    rw [merge,extract_layer b e,extract_layer b e,extract_layer b e,slot_sum,scale e,scale e]
  map_smul' c z := by
    obtain ⟨n,x,rfl⟩ := rep t D z
    rw [RingHom.id_apply,←map_smul,extract_layer b e,extract_layer b e]
    exact (Cech.act_slot (k:=k) c n x).symm

theorem bijective :
    Function.Bijective (toPrincipal b e) := by
  constructor
  · intro v w h
    obtain ⟨n,x,rfl⟩ := rep t D v
    obtain ⟨m,y,rfl⟩ := rep t D w
    apply (same b e n m x y).mpr
    exact (extract_layer b e n x).symm.trans (h.trans (extract_layer b e m y))
  · intro w
    obtain ⟨n,x,rfl⟩ := slot_rep w
    exact ⟨layer t D n x,extract_layer b e n x⟩

def equiv : H t D ≃ₗ[R] Principal k D :=
  LinearEquiv.ofBijective (toPrincipal b e) (bijective b e)

theorem equiv_layer (n : ℕ) (x : D) :
    equiv b e (layer t D n x) = slot (k:=k) n x :=
  extract_layer b e n x

theorem inverse_slot (n : ℕ) (x : D) :
    (equiv b e).symm (slot (k:=k) n x) = layer t D n x := by
  rw [←equiv_layer b e,LinearEquiv.symm_apply_apply]

#print axioms extract_layer
#print axioms toPrincipal
#print axioms bijective
#print axioms equiv
#print axioms equiv_layer
#print axioms inverse_slot
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
