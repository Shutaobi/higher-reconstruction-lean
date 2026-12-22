import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeTupleClosed31
import Mathlib.Topology.Order.OrderClosed

/-! The strict locus uses the actual doubled label set and does not
replace it by an unordered chamber. On the canonical closure, the
closed reflection and real-axis equalities then give an actual
native ordered configuration. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWStrictWhole31 (b n : ℕ) : Set (CF31ARRTWEllipsoidProduct31 b n) :=
  {w | (∀ i : Fin (b+1), 0 < (cf31ARRTWWholeTuple31 w (.inl i)).2) ∧
    Function.Injective (cf31ARRTWWholeTuple31 w) ∧
    StrictMono (fun i : Fin n => (cf31ARRTWWholeTuple31 w (.inr (.inr i))).1)}

theorem cf31ARRTWStrictWhole_isOpen31 : IsOpen (cf31ARRTWStrictWhole31 b n) := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let p (i : Fin (b+1)) : Set X := {w | 0 < (cf31ARRTWWholeTuple31 w (.inl i)).2}
  let J := CFDoubleLabels31 b n
  let d (i j : J) : Set X :=
    {w | i ≠ j → cf31ARRTWWholeTuple31 w i ≠ cf31ARRTWWholeTuple31 w j}
  let o (i j : Fin n) : Set X :=
    {w | i < j → (cf31ARRTWWholeTuple31 w (.inr (.inr i))).1 <
      (cf31ARRTWWholeTuple31 w (.inr (.inr j))).1}
  have hp (i : Fin (b+1)) : IsOpen (p i) :=
    isOpen_lt continuous_const (cf31ARRTWWholeTuple_continuous31 (.inl i)).snd
  have hd (i j : J) : IsOpen (d i j) := by
    by_cases h : i = j
    · have e : d i j = Set.univ := by
        ext w
        exact ⟨fun _ => Set.mem_univ _,fun _ he => (he h).elim⟩
      rw [e]
      exact isOpen_univ
    · let T : Set X := {w | cf31ARRTWWholeTuple31 w i = cf31ARRTWWholeTuple31 w j}
      have hc : IsClosed T :=
        isClosed_eq (cf31ARRTWWholeTuple_continuous31 i) (cf31ARRTWWholeTuple_continuous31 j)
      have e : d i j = Tᶜ := by
        ext w
        exact ⟨fun he => he h,fun he _ => he⟩
      rw [e]
      exact hc.isOpen_compl
  have ho (i j : Fin n) : IsOpen (o i j) := by
    by_cases h : i < j
    · let T : Set X := {w | (cf31ARRTWWholeTuple31 w (.inr (.inr i))).1 <
          (cf31ARRTWWholeTuple31 w (.inr (.inr j))).1}
      have e : o i j = T := by
        ext w
        exact ⟨fun he => he h,fun he _ => he⟩
      rw [e]
      exact isOpen_lt (cf31ARRTWWholeTuple_continuous31 (.inr (.inr i))).fst
        (cf31ARRTWWholeTuple_continuous31 (.inr (.inr j))).fst
    · have e : o i j = Set.univ := by
        ext w
        exact ⟨fun _ => Set.mem_univ _,fun _ he => (h he).elim⟩
      rw [e]
      exact isOpen_univ
  have eq : cf31ARRTWStrictWhole31 b n = (⋂ i, p i) ∩ ((⋂ i, ⋂ j, d i j) ∩ (⋂ i, ⋂ j, o i j)) := by
    ext w
    simp only [cf31ARRTWStrictWhole31, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter, p, d, o]
    constructor
    · rintro ⟨pp,dd,oo⟩
      exact ⟨pp,fun _ _ h e => h (dd e),fun _ _ h => oo h⟩
    · rintro ⟨pp,dd,oo⟩
      refine ⟨pp,?_ ,?_⟩
      · intro i j e
        by_contra hn
        exact dd i j hn e
      · intro i j h
        exact oo i j h
  rw [eq]
  exact (isOpen_iInter_of_finite hp).inter
    ((isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (hd i))).inter
      (isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (ho i))))

def cf31ARRTWStrictWhole_toDouble31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (hs : w ∈ cf31ARRTWStrictWhole31 b n) :
    CF31ARRTWOriginalOpenDouble31 b n :=
  ⟨cf31ARRTWWholeTuple31 w,hs.2.1,hs.1,cf31ARRTWWholeTuple_reflected31 hw,
    cf31ARRTWWholeTuple_ground31 hw,hs.2.2⟩

theorem cf31ARRTWOpenEllipsoid_memStrictWhole31 (U : CFConfPlus31 ℝ b n) :
    cf31ARRTWOpenEllipsoid31 U ∈ cf31ARRTWStrictWhole31 b n := by
  have e : cf31ARRTWWholeTuple31 (cf31ARRTWOpenEllipsoid31 U) =
      cf31DoubleOpenPoint (cf31ARRTWOpenCentred U) :=
    funext (cf31ARRTWOpenEllipsoid_wholeRead31 U)
  change (∀ i : Fin (b+1), 0 < (cf31ARRTWWholeTuple31 (cf31ARRTWOpenEllipsoid31 U) (.inl i)).2)
    ∧ Function.Injective (cf31ARRTWWholeTuple31 (cf31ARRTWOpenEllipsoid31 U))
    ∧ StrictMono (fun i : Fin n =>
      (cf31ARRTWWholeTuple31 (cf31ARRTWOpenEllipsoid31 U) (.inr (.inr i))).1)
  rw [e]
  exact ⟨(cf31ARRTWOpenCentred U).positive,
    cf31DoubleOpenPoint_injective _,(cf31ARRTWOpenCentred U).ordered⟩

#print axioms cf31ARRTWStrictWhole_isOpen31
#print axioms cf31ARRTWStrictWhole_toDouble31
#print axioms cf31ARRTWOpenEllipsoid_memStrictWhole31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
