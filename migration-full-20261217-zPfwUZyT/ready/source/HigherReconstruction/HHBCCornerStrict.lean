import HigherReconstruction.HHBCCornerChain
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
open BarTriangular BarCoderivation BarVariation HHBarMap
open scoped Classical
universe u
variable {k A B O : Type u} [Field k]
variable (H : Incidence A O) (J : Incidence B O) (t : O)

theorem letters_inj : Function.Injective (letters (k:=k) H t) :=
  (Finsupp.leftInverse_lcomapDomain_mapDomain (R:=k) (M:=k) Subtype.val Subtype.val_injective).injective

theorem strict (f : List A → Letters k B) (hf : Closed H J t f)
    (uA : End H t) (uB : End J t) (hs : Strict uA.val uB.val f) :
    Strict uA uB (rows H J t f) := by
  constructor
  · apply letters_inj J t
    rw [read _ _ _ _ hf,letters,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    exact hs.unit
  · intro w hu hn
    apply letters_inj J t
    rw [map_zero,read _ _ _ _ hf]
    exact hs.higher _ (List.mem_map_of_mem hu) (by simpa using hn)

theorem minimal (g : A → ℤ) (m : Ops k A) (hm : Closed H H t m)
    (M : Minimal g m) : Minimal (g ∘ Subtype.val) (atObject H t m) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply letters_inj H t
    rw [read_self H t m hm,map_zero]
    exact M.empty
  · intro i
    apply letters_inj H t
    rw [read_self H t m hm,map_zero]
    exact M.unary _
  · intro w a ha
    have e : a.val ∈ (m (w.map Subtype.val)).support := by
      apply Finsupp.mem_support_iff.mpr
      have q : (atObject H t m w) a ≠ 0 := Finsupp.mem_support_iff.mp ha
      exact q
    rw [← grade_map H t g w]
    exact M.grade _ _ e
  · intro w
    apply incl_inj H t
    have h := insertion H t g m hm
    calc
      _ = insertionBar g m (insertionBar g m (word (w.map Subtype.val))) := by
        rw [show incl H t (insertionBar (g ∘ Subtype.val) (atObject H t m)
          (insertionBar (g ∘ Subtype.val) (atObject H t m) (word w))) =
          insertionBar g m (incl H t (insertionBar (g ∘ Subtype.val)
            (atObject H t m) (word w))) from LinearMap.congr_fun h _]
        rw [show incl H t (insertionBar (g ∘ Subtype.val) (atObject H t m) (word w)) =
          insertionBar g m (incl H t (word w)) from LinearMap.congr_fun h _,incl_word]
      _ = _ := by rw [M.square,map_zero]

#print axioms strict
#print axioms minimal
end HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
end
