import HigherReconstruction.DiagonalPointLine
import HigherReconstruction.HHBarCharContractions

/-!
# A nilpotence bound in the actual reduced primitive corner
The unit-vacuum kernel is a nilpotent ideal, not merely a family of
individually nilpotent operators.  Every word of the indicated length
vanishes even when each factor is different.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
variable [Fintype I] {s : Option I} {U : Set I} {X Y : End A I}
open Characteristic.Point

abbrev covector (A : Type*) [CommRing A] (i : I) : Module.Dual (Periodic A) (I → Periodic A) :=
  LinearMap.proj i

def Good (s : Option I) (U : Set I) (i : I) : Prop := i ∉ U ∧ some i ≠ s

def Depth (s : Option I) (U : Set I) (n : ℕ) (x : Fock A I) : Prop :=
  ∀ w : List I, w.length = n → (∀ i ∈ w, Good s U i) → mono (covector A) w x = 0

omit [DecidableEq I] in
theorem top (s : Option I) (U : Set I) (x : Fock A I) :
    Depth s U (Fintype.card I + 1) x := by
  intro w hw _
  rw [not_nodup (covector A) (w:=w) (fun hn => by have := hn.length_le_card; omega),
    LinearMap.zero_apply]

omit [DecidableEq I] [Fintype I] in
theorem drop {n : ℕ} {x : Fock A I} (h : Depth s U (n+1) x) (i : I) (hi : Good s U i) :
    Depth s U n (lower A i x) := by
  intro w hw hw'
  have e := h (w++[i]) (by simp [hw]) (by
    intro j hj
    rcases List.mem_append.mp hj with t|t
    · exact hw' j t
    · simpa only [List.mem_singleton.mp t] using hi)
  rw [mono_append,mono_cons,mono_nil,mul_one] at e
  exact e

omit [DecidableEq I] [Fintype I] in
theorem zero {x : Fock A I} (h : Depth s U 0 x) : x = 0 :=
  h [] rfl (by simp)

def Trivial (s : Option I) (U : Set I) (X : End A I) : Prop := Slice s U X ∧ X 1 = 0

theorem commute_word (t : List (End A I)) (h : ∀ Z ∈ t, Trivial s U Z)
    {i : I} (hi : Good s U i) : Commute (lower A i) t.prod := by
  induction t with
  | nil => exact Commute.one_right _
  | cons x t ih =>
    exact ((h x List.mem_cons_self).1.triv i hi.1 hi.2).mul_right
      (ih fun a ha => h _ (List.mem_cons_of_mem _ ha))

theorem depth_word (t : List (End A I)) (h : ∀ Z ∈ t, Trivial s U Z)
    (n : ℕ) (hn : n+1 ≤ t.length) {x : Fock A I} (hx : Depth s U n x) :
    t.prod x = 0 := by
  induction n generalizing t x with
  | zero => rw [zero hx,map_zero]
  | succ n ih =>
    cases t with
    | nil => simp at hn
    | cons Z t =>
      have hh : ∀ Y ∈ t, Trivial s U Y := fun Y hY => h _ (List.mem_cons_of_mem _ hY)
      have hn' : n+1 ≤ t.length := by rw [List.length_cons] at hn; omega
      rw [List.prod_cons,Module.End.mul_apply]
      apply (h Z List.mem_cons_self).1.vanishes (h Z List.mem_cons_self).2
      intro i hi
      by_cases d : i ∈ U
      · cases t with
        | nil => simp at hn'
        | cons Y r =>
          rw [List.prod_cons,Module.End.mul_apply]
          exact DFunLike.congr_fun ((hh Y List.mem_cons_self).1.kill i d) (r.prod x)
      · have a : Good s U i := ⟨d,hi⟩
        have b := DFunLike.congr_fun (commute_word _ hh a).eq x
        exact b.trans (ih t hh hn' (drop hx i a))

theorem nil_word (t : List (End A I)) (h : ∀ Z ∈ t, Trivial s U Z)
    (ht : Fintype.card I + 2 ≤ t.length) : t.prod = 0 :=
  LinearMap.ext fun x => depth_word t h _ ht (top s U x)

theorem nil (h : Trivial s U X) : X^(Fintype.card I + 2) = 0 := by
  rw [← List.prod_replicate]
  apply nil_word (s:=s) (U:=U) _ _ (by simp)
  intro a ha
  exact (List.mem_replicate.mp ha).2.symm ▸ h

#print axioms depth_word
#print axioms nil_word
#print axioms nil
end HigherReconstruction.PointRecovery.Corner
end
