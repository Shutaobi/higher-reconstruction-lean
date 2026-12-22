import HigherReconstruction.PairedExteriorReduction
import HigherReconstruction.KoszulFiniteExtension

/-!
# Repeated paired cones for a finite corrected coordinate family

The old source exterior directions are retained. Each new coordinate
is added on both source and target, with its exact specialized weight.
-/

namespace HigherReconstruction.PairedFiniteReduction

open CompletedDiagonalOperators ExteriorCoordinates KoszulExteriorCone
open KoszulFiniteExtension PairedExteriorReduction

noncomputable section

variable {R T V J : Type*} [CommRing R] [CommRing T] [AddCommGroup V] [Module R V] [Fintype J]

def sideWeight (a : Module.Dual R V) (w : J → R) : Module.Dual R (V × (J → R)) :=
  a.comp (LinearMap.fst R V (J → R)) + (dot w).comp (LinearMap.snd R V (J → R))

theorem sideWeight_apply (a : Module.Dual R V) (w : J → R) (x : V) (y : J → R) :
    sideWeight a w (x, y) = a x + dot w y := rfl

def baseSplit (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) :
    (V × (Fin (n + 1) → R)) ≃ₗ[R] (V × (Fin n → R)) × R :=
  ((LinearEquiv.refl R V).prodCongr (finSplitLast R n)).trans
    (LinearEquiv.prodAssoc R V (Fin n → R) R).symm

theorem side_split {n : ℕ} (a : Module.Dual R V) (w : Fin (n + 1) → R) :
    (sideWeight a w).comp (baseSplit R V n).symm.toLinearMap =
      splitWeight (sideWeight a (fun j : Fin n ↦ w j.castSucc)) (w (Fin.last n)) := by
  apply LinearMap.ext
  rintro ⟨⟨v, x⟩, r⟩
  have hs : dot w ((finSplitLast R n).symm (x, r)) =
      dot (fun j : Fin n ↦ w j.castSucc) x + w (Fin.last n) * r :=
    LinearMap.congr_fun (dot_split w) (x, r)
  change a v + dot w ((finSplitLast R n).symm (x, r)) =
    (a v + dot (fun j : Fin n ↦ w j.castSucc) x) + w (Fin.last n) * r
  rw [hs, add_assoc]

theorem side_unsplit {n : ℕ} (a : Module.Dual R V) (w : Fin (n + 1) → R) :
    (splitWeight (sideWeight a (fun j : Fin n ↦ w j.castSucc)) (w (Fin.last n))).comp
        (baseSplit R V n).toLinearMap = sideWeight a w := by
  rw [← side_split]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem dot_unsplit {n : ℕ} (w : Fin (n + 1) → R) :
    (splitWeight (dot (fun j : Fin n ↦ w j.castSucc)) (w (Fin.last n))).comp
        (finSplitLast R n).toLinearMap = dot w := by
  rw [← dot_split]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

def emptyProd (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    V ≃ₗ[R] V × (Fin 0 → R) where
  toFun x := (x, 0)
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (Subsingleton.elim _ _)
  map_add' x y := by simp
  map_smul' r x := by simp

@[simp] theorem empty_dot (w : Fin 0 → R) : dot w = 0 := by
  apply LinearMap.ext
  intro x
  simp [dot_apply]

/-- The actual recursive projection: at each induction step use the
pair of literal exterior cone maps, not a choice of a quasi-isomorphism. -/
def appendFinite {f : R →+* T} {a : Module.Dual R V}
    (q : Reduction f (contract a) (contract (0 : Module.Dual T (Fin 0 → T))))
    (n : ℕ) (w : Fin n → R) :
    Reduction f (contract (sideWeight a w)) (contract (dot (fun i ↦ f (w i)))) := by
  induction n with
  | zero =>
    have h := congr q (emptyProd R V) (LinearEquiv.refl T (Fin 0 → T))
    have hr : a.comp (emptyProd R V).symm.toLinearMap = sideWeight a w := by
      rw [sideWeight, empty_dot, LinearMap.zero_comp, add_zero]
      rfl
    have ht : (0 : Module.Dual T (Fin 0 → T)).comp
        (LinearEquiv.refl T (Fin 0 → T)).symm.toLinearMap = dot (fun i ↦ f (w i)) := by
      rw [LinearMap.zero_comp, empty_dot]
    rw [hr, ht] at h
    exact h
  | succ n ih =>
    let w₀ := fun i : Fin n ↦ w i.castSucc
    have h := congr (append (ih w₀) (w (Fin.last n)))
      (baseSplit R V n).symm (finSplitLast T n).symm
    change Reduction f (contract ((splitWeight (sideWeight a w₀) (w (Fin.last n))).comp
      (baseSplit R V n).toLinearMap))
      (contract ((splitWeight (dot fun i : Fin n ↦ f (w i.castSucc)) (f (w (Fin.last n)))).comp
        (finSplitLast T n).toLinearMap)) at h
    rw [show w₀ = (fun i : Fin n ↦ w i.castSucc) from rfl, side_unsplit] at h
    have ht := dot_unsplit (fun i : Fin (n + 1) ↦ f (w i))
    rw [ht] at h
    exact h

#print axioms side_split
#print axioms appendFinite

end

end HigherReconstruction.PairedFiniteReduction

