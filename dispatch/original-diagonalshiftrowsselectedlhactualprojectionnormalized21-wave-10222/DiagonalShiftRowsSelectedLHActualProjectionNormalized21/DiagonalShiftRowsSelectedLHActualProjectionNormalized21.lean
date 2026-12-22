import HigherReconstruction.DiagonalShiftRowsSelectedLHActualDeltaHEndpoint21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualDeltaHInterior21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedNormalization21

/-! Strict normalization of the actual perturbed projection on its
original composable input words. At the endpoints δH has an extra H
term; AH=0 removes that term. The remaining marked terms have strictly
smaller length but still have at least two letters. In the two-letter
endpoint case this follows from δH killing actual singletons. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private abbrev selectedLHActualShortMarker21 (i u j : Slot.{0}) (n : ℕ) :=
  Supported k (fun w : List (Letter S) =>
    ((inc S).Path i j w ∧ one S u ∈ w) ∧ (2 ≤ w.length ∧ w.length < n))

private theorem selectedLHActualLeftRetained21 {u j : Slot.{0}}
    {w : List (Letter S)} (p : (inc S).Path u j w) (hn : w ≠ []) :
    word [one S u] * selectedLHProjectPerturbationStep21 S C (word w) ∈
      selectedLHActualShortMarker21 S u u j (w.length+1) := by
  by_cases h : 2 ≤ w.length
  · have uword : word (k:=k) [one S u] ∈
        Supported k (fun v : List (Letter S) => v = [one S u]) := supported_word rfl
    have up : (inc S).Path u u [one S u] := .cons rfl rfl (.nil _)
    apply supported_mul uword (selectedLHActualDeltaH_pathDrop21 S C p)
    intro a b ha hb
    subst a
    obtain ⟨pb,nb⟩ := hb
    refine ⟨⟨path_join up pb,List.mem_append_left b (by simp)⟩,?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have hp := List.length_pos_iff.mpr hn
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
    rw [selectedLHActualDeltaH_singletonZero21 S C a, mul_zero]
    exact Submodule.zero_mem _

private theorem selectedLHActualRightRetained21 {i u : Slot.{0}}
    {w : List (Letter S)} (p : (inc S).Path i u w) (hn : w ≠ []) :
    selectedLHProjectPerturbationStep21 S C (word w) * word [one S u] ∈
      selectedLHActualShortMarker21 S i u u (w.length+1) := by
  by_cases h : 2 ≤ w.length
  · have uword : word (k:=k) [one S u] ∈
        Supported k (fun v : List (Letter S) => v = [one S u]) := supported_word rfl
    have up : (inc S).Path u u [one S u] := .cons rfl rfl (.nil _)
    apply supported_mul (selectedLHActualDeltaH_pathDrop21 S C p) uword
    intro a b ha hb
    subst b
    obtain ⟨pa,na⟩ := ha
    refine ⟨⟨path_join pa up,List.mem_append_right a (by simp)⟩,?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have hp := List.length_pos_iff.mpr hn
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
    rw [selectedLHActualDeltaH_singletonZero21 S C a, zero_mul]
    exact Submodule.zero_mem _

private theorem selectedLHActualFindMarker21 {u : Slot.{0}} {w : List (Letter S)}
    (h : one S u ∈ w) : ∃ l r, w = (l++[one S u])++r := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
      rcases List.mem_cons.mp h with e | t
      · subst a
        exact ⟨[],w,rfl⟩
      · obtain ⟨l,r,h⟩ := ih t
        exact ⟨a::l,r,congrArg (List.cons a) h⟩

private theorem selectedLHActualDegenerateCoreZero21 {u : Slot.{0}}
    {x : Words k S.labels.Label} (hx : x ∈ Degenerate k (S.unitLabel u)) :
    corestrict x = 0 := by
  apply BarVariation.linear_kill (corestrict (k:=k) (A:=S.labels.Label)) _ hx
  intro v hv
  rw [corestrict_word]
  cases v with
  | nil => rfl
  | cons a v =>
      cases v with
      | nil => exact (by simpa using hv.2 : False).elim
      | cons b v => rfl

theorem selectedLHActualProjectionTaylor_higherUnitZero21 {i u j : Slot.{0}}
    {w : List (Letter S)} (p : (inc S).Path i j w)
    (hm : one S u ∈ w) (hn : 2 ≤ w.length) :
    selectedLHProjectionTaylor21 S C w = 0 := by
  let A := selectedLHPerturbedProjection21 S C
  let N := selectedLHProjectPerturbationStep21 S C
  let f : Words k (Letter S) →ₗ[k] Letters k S.labels.Label := corestrict.comp A
  have killH (x : Words k (Letter S)) : f (selectedLHBarHomotopy21 S C x) = 0 := by
    have e := LinearMap.congr_fun (selectedLHPerturbedProjection_homotopyZero21 S C) x
    change A (selectedLHBarHomotopy21 S C x) = 0 at e
    change corestrict (A (selectedLHBarHomotopy21 S C x)) = 0
    rw [e, map_zero]
  have aux : ∀ n (v : List (Letter S)), v.length = n →
      ∀ (a b : Slot.{0}), (inc S).Path a b v → one S u ∈ v → 2 ≤ v.length →
        f (word v) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v nv a b vp vm vn
      have hp : selectedLHTensorProjection21 S C (word v) ∈ Degenerate k (S.unitLabel u) :=
        selectedLHActualProjectionDegenerate21 S C u (supported_word ⟨vm,vn⟩)
      have hP := selectedLHActualDegenerateCoreZero21 S hp
      have e := LinearMap.congr_fun (selectedLHPerturbedProjection_fixedPoint21 S C) (word v)
      change A (word v) = selectedLHTensorProjection21 S C (word v) + A (N (word v)) at e
      change corestrict (A (word v)) = 0
      rw [e, map_add, hP, zero_add]
      change f (N (word v)) = 0
      have shorter {x : Words k (Letter S)}
          (hx : x ∈ selectedLHActualShortMarker21 S a u b v.length) : f x = 0 := by
        apply BarVariation.linear_kill f _ hx
        intro z hz
        exact ih z.length (lt_of_lt_of_eq hz.2.2 nv) z rfl a b hz.1.1 hz.1.2 hz.2.1
      obtain ⟨l,r,he⟩ := selectedLHActualFindMarker21 S vm
      subst v
      obtain ⟨s,left,rp⟩ := Composable.cut vp
      obtain ⟨t,lp,mp⟩ := Composable.cut left
      have up : (inc S).Path u u [one S u] := .cons rfl rfl (.nil _)
      obtain ⟨ht,hs⟩ := Composable.ends mp up (List.cons_ne_nil _ _)
      subst t
      subst s
      cases l with
      | nil =>
          have h : a = u := by
            cases lp
            rfl
          subst a
          have nr : r ≠ [] := by
            intro hz
            subst r
            simp at vn
          change f (N (word (one S u::r))) = 0
          rw [selectedLHActualDeltaHLeftUnit21 S C rp nr, map_sub, killH, sub_zero]
          exact shorter (selectedLHActualLeftRetained21 S C rp nr)
      | cons c l =>
          cases r with
          | nil =>
              have h : b = u := by
                cases rp
                rfl
              subst b
              have nl : c::l ≠ [] := List.cons_ne_nil _ _
              simp only [List.append_nil]
              rw [selectedLHActualDeltaHRightUnit21 S C lp nl, map_add, map_smul,
                killH, smul_zero, add_zero]
              apply shorter
              simpa only [List.append_nil, List.length_append, List.length_cons,
                List.length_nil] using selectedLHActualRightRetained21 S C lp nl
          | cons d r =>
              exact shorter (selectedLHActualDeltaHInterior_retained21 S C lp rp
                (List.cons_ne_nil _ _) (List.cons_ne_nil _ _))
  exact aux w.length w rfl i j p hm hn

#print axioms selectedLHActualProjectionTaylor_higherUnitZero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
