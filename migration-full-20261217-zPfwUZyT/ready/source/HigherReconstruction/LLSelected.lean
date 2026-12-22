import HigherReconstruction.LLRow
/-! The suffix coefficient and curvature equations on precisely the
finite witnesses retained by §3.2, including inactive-slot padding. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable {O : Type z} {H : Incidence A O} {H' : Incidence B O}
    {L : Layout O N} {a : Fin 4} {δ : Mat k A N} {g : A → ℤ} {h : B → ℤ}
    {F : List A → Letters k B}

abbrev active (L : Layout O N) (a : Fin 4) := (L.active a).sort (· ≤ ·)

theorem suffix_closed (d : L.Typed H a a δ) (up : Upper δ)
    (S : List (Fin N)) (cut : List.IsSuffix S (active L a)) :
    Closed S δ := by
  obtain ⟨r,hr⟩ := cut
  have sorted : List.Pairwise (· ≤ ·) (r ++ S) := by
    rw [hr]
    exact Finset.sort_sorted _ _
  intro i hi j hj
  by_contra nz
  obtain ⟨b,hb⟩ := Finsupp.support_nonempty_iff.mpr nz
  have s : j ∈ active L a := (Finset.mem_sort _).mpr (d _ _ _ hb).2.1
  rw [← hr,List.mem_append] at s
  have nj := (List.pairwise_append.mp sorted).2.2 j (s.resolve_right hj) i hi
  exact nz (up i j nj)

theorem suffix_drop {S : List (Fin N)} {i : Fin N}
    (cut : List.IsSuffix (i::S) (active L a)) : List.IsSuffix S (active L a) := by
  obtain ⟨r,hr⟩ := cut
  exact ⟨r++[i],by simpa only [List.append_assoc,List.singleton_append] using hr⟩

structure Lifted (L : Layout O N) (a : Fin 4) (F : List A → Letters k B)
    (H' : Incidence B O) (h : B → ℤ) (m' : Ops k B) (δ : Mat k A N) : Prop where
  upper : Upper (image F δ)
  typed : L.Typed H' a a (image F δ)
  grade : IsGrade h (fun _ => 0) (fun _ => 0) 0 (image F δ)
  mc : curved m' (image F δ) = 0
  tails : ∀ S, List.IsSuffix S (active L a) →
    image F (keep S δ) = keep S (image F δ) ∧ curved m' (keep S (image F δ)) = 0
  attach : ∀ i S, List.IsSuffix (i::S) (active L a) →
    offRow (image F δ) i S = onRow F (keep S δ) (offRow δ i S)

theorem transfer {m : Ops k A} {m' : Ops k B}
    (c : CoalChain g h m m' F) (m0 : m [] = 0) (m0' : m' [] = 0)
    (ft : IncidenceRow H H' F)
    (fg : ∀ w, w ≠ [] → ∀ b ∈ (F w).support, h b = degree g w)
    (up : Upper δ) (d : L.Typed H a a δ) (dg : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (mc : curved m δ = 0) : Lifted L a F H' h m' δ := by
  have up' := image_upper δ F up
  have d' := image_typed d ft
  have mc' := lift_mc δ up c m0 m0' mc
  refine ⟨up',d',image_grade dg fg,mc',?_,?_⟩
  · intro S cut
    exact ⟨kept_image S δ (suffix_closed d up S cut) up F,
      kept_mc S _ (suffix_closed d' up' S cut) up' m' m0' mc'⟩
  · intro i S cut
    exact actual_offRow F S δ i (suffix_closed d up S (suffix_drop cut))
      (suffix_closed d up (i::S) cut) up

#print axioms transfer

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
