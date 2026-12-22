import D5GeoKMUniversalResidualOverlapFactors
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Literal overlap domains of the old projective ratio charts.
On the chart for r, crossing to s>r asks that every newly switched
U-coordinate be nonzero. On the chart for s the same overlap asks for
the switched V-coordinates. Each side is one principal open. The
ring-map versions include the completed native pivots without claiming
the construction of an open immersion into X_c here. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u v
open W4Universal
variable (K : Type u) [CommRing K]
variable {S : Type v} [CommRing S]

def lastChangedRatio (s : Fin 5) : Fin 4 :=
  ⟨s.val - 1, by have hs := s.isLt; omega⟩
def firstChangedRatio (r s : Fin 5) (hrs : r < s) : Fin 4 :=
  ⟨r.val, by
    have hs := s.isLt
    have hlt : r.val < s.val := hrs
    omega⟩

theorem old_right_pivot_overlap (r s : Fin 5) (hrs : r < s)
    (f : EAt K r →+* S) (x : PrimeSpectrum S) :
    (∀ j : Fin 4, r ≤ j.castSucc → j.castSucc < s →
      x ∈ PrimeSpectrum.basicOpen (f (projectiveValueAt K r j))) ↔
      x ∈ PrimeSpectrum.basicOpen (f (projectiveValueAt K r (lastChangedRatio s))) := by
  have hlt : r.val < s.val := hrs
  have hlast1 : r ≤ (lastChangedRatio s).castSucc := by
    change r.val ≤ s.val - 1
    omega
  have hlast2 : (lastChangedRatio s).castSucc < s := by
    change s.val - 1 < s.val
    omega
  constructor
  · intro h
    exact h (lastChangedRatio s) hlast1 hlast2
  · intro h j hrj hjs
    have hjlast : j.castSucc ≤ (lastChangedRatio s).castSucc := by
      have h : j.val < s.val := hjs
      change j.val ≤ s.val - 1
      omega
    have he : f (projectiveValueAt K r (lastChangedRatio s)) =
        f (projectiveValueAt K r j) *
          f (eAtCoeff K r (rightInterval K j.castSucc (lastChangedRatio s).castSucc)) := by
      rw [actual_ratio_right_switch_multiple K r j (lastChangedRatio s) hrj hjlast, map_mul]
    have hl : PrimeSpectrum.basicOpen (f (projectiveValueAt K r (lastChangedRatio s))) ≤
        PrimeSpectrum.basicOpen (f (projectiveValueAt K r j)) := by
      rw [he, PrimeSpectrum.basicOpen_mul]
      exact inf_le_left
    exact hl h

theorem old_left_pivot_overlap (r s : Fin 5) (hrs : r < s)
    (f : EAt K s →+* S) (x : PrimeSpectrum S) :
    (∀ j : Fin 4, r ≤ j.castSucc → j.castSucc < s →
      x ∈ PrimeSpectrum.basicOpen (f (projectiveValueAt K s j))) ↔
      x ∈ PrimeSpectrum.basicOpen (f (projectiveValueAt K s (firstChangedRatio r s hrs))) := by
  have hfirst : (firstChangedRatio r s hrs).castSucc = r := Fin.ext rfl
  constructor
  · intro h
    have hf : (firstChangedRatio r s hrs).castSucc < s := by
      rw [hfirst]
      exact hrs
    exact h (firstChangedRatio r s hrs) (le_of_eq hfirst.symm) hf
  · intro h j hrj hjs
    have hfirstj : (firstChangedRatio r s hrs).castSucc ≤ j.castSucc := by
      rw [hfirst]
      exact hrj
    have he : f (projectiveValueAt K s (firstChangedRatio r s hrs)) =
        f (projectiveValueAt K s j) *
          f (eAtCoeff K s (rightInterval K (firstChangedRatio r s hrs).castSucc j.castSucc)) := by
      rw [actual_ratio_left_switch_multiple K s (firstChangedRatio r s hrs) j hfirstj hjs, map_mul]
    have hl : PrimeSpectrum.basicOpen (f (projectiveValueAt K s (firstChangedRatio r s hrs))) ≤
        PrimeSpectrum.basicOpen (f (projectiveValueAt K s j)) := by
      rw [he, PrimeSpectrum.basicOpen_mul]
      exact inf_le_left
    exact hl h

#print axioms old_right_pivot_overlap
#print axioms old_left_pivot_overlap

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
