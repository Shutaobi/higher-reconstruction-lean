import HigherReconstruction.DiagonalExteriorMonomials
import HigherReconstruction.KoszulExteriorCone

/-!
# The actual top exterior word, including its ordering

The word uses the ordering of the recursive finite basis. Its reverse
will be used for left multiplication and its forward order on the right.
-/

namespace HigherReconstruction.DiagonalExterior
noncomputable section
open CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis KoszulExteriorCone
variable {R I J : Type*} [CommRing R]

def word (R : Type*) [CommRing R] [DecidableEq I] : List I → Ext R (I → R)
  | [] => 1
  | i :: s => ExteriorAlgebra.ι R (Pi.single i 1) * word R s

theorem word_map [DecidableEq I] [DecidableEq J] (e : I → J)
    (L : (I → R) →ₗ[R] (J → R)) (he : ∀ i, L (Pi.single i 1) = Pi.single (e i) 1)
    (s : List I) : word R (s.map e) = ExteriorAlgebra.map L (word R s) := by
  induction s with
  | nil => rw [List.map_nil,word,word,map_one]
  | cons i s ih => rw [List.map_cons,word,word,ih,map_mul,ExteriorAlgebra.map_apply_ι,he]

theorem insert_single (n : ℕ) (i : Fin n) :
    insertFin R n (Pi.single i 1) = Pi.single i.succ 1 := by
  funext j
  change Fin.cons (α := fun _ : Fin (n+1) => R) 0 (Pi.single i 1) j = _
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [Fin.cons_zero,Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
  · simp only [Fin.cons_succ,Pi.single_apply,Fin.succ_inj]

theorem axis_single (n : ℕ) : axisFin R n = Pi.single 0 1 := by
  funext j
  change Fin.cons (α := fun _ : Fin (n+1) => R) 1 0 j = _
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [Fin.cons_zero,Pi.single_eq_same]
  · rw [Fin.cons_succ,Pi.single_eq_of_ne (Fin.succ_ne_zero l)]
    rfl

theorem word_fin (n : ℕ) :
    word R (List.finRange n) = exteriorFinBasis R n (summit n) := by
  induction n with
  | zero => rw [expand_zero]; rfl
  | succ n ih =>
    rw [List.finRange_succ,word,word_map _ (insertFin R n) (insert_single n),
      ih,summit,expand_new,axis_single]

variable [Fintype I]
def enumeration (I : Type*) [Fintype I] : List I :=
  (List.finRange (Fintype.card I)).map (Fintype.equivFin I).symm

theorem enumeration_nodup (I : Type*) [Fintype I] : (enumeration I).Nodup :=
  (List.nodup_finRange _).map (Fintype.equivFin I).symm.injective

theorem enumeration_all (i : I) : i ∈ enumeration I :=
  List.mem_map.mpr ⟨_,List.mem_finRange _,(Fintype.equivFin I).symm_apply_apply i⟩

def omegaForm (R I : Type*) [CommRing R] [Fintype I] : Ext R (I → R) :=
  exteriorPiBasis R I (summit (Fintype.card I))

theorem full_word [DecidableEq I] : word R (enumeration I) = omegaForm R I := by
  let f := (Fintype.equivFin I).symm
  let L := (piCongr R f).toLinearMap
  have he (i : Fin (Fintype.card I)) : L (Pi.single i 1) = Pi.single (f i) 1 := by
    funext j
    change (Pi.single i 1 : Fin (Fintype.card I) → R) (f.symm j) = _
    simp only [Pi.single_apply,Equiv.symm_apply_eq]
  rw [enumeration,word_map _ L he,word_fin,omegaForm,exteriorPiBasis,Module.Basis.map_apply]
  rfl

#print axioms word_fin
#print axioms full_word
end
end HigherReconstruction.DiagonalExterior
