import HigherReconstruction.FMTriple
import HigherReconstruction.FMChoose
import HigherReconstruction.FMHeight

/-!
# Prime flags rule out socles of the first and the second hypersurface cuts
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
variable [IsLocalRing S]

theorem end_seq {d n : ℕ} (h : Parameters S d) (le : n ≤ d) :
    ∃ l : List S, l.length = n ∧ Weak S l ∧ ∀ x ∈ l, x ∈ maximalIdeal S := by
  obtain ⟨l,hl,gen,r⟩ := h
  have eq := List.take_append_drop (d-n) l
  refine ⟨l.drop (d-n),by rw [List.length_drop,hl];omega,?_,?_⟩
  · exact suffix (l.take (d-n)) _ (eq.symm ▸ r)
  · intro x hx
    rw [←gen]
    exact entry (List.mem_of_mem_drop hx)

theorem first_two {x y : S} (r : Weak S [y,x]) :
    x ≠ 0 ∧ NZ (Ideal.span {x}) y := by
  rw [Weak] at r
  constructor
  · have e := last_nz r.1
    rintro rfl
    exact one_ne_zero (e 1 (by rw [zero_mul];exact Ideal.zero_mem _))
  · intro u hu
    have t := r.2 u
    rw [Depth.scalar,ideal,ideal,bot_sup_eq] at t
    exact t hu

variable [IsDomain S]

theorem first_socle {d : ℕ} (h : Parameters S d) (le : 2 ≤ d) {f : S} (hf : f ≠ 0) :
    ZeroSocle (Ideal.span {f}) := by
  obtain ⟨l,hl,r,hm⟩ := end_seq h le
  rcases l with _|⟨y,_|⟨x,_|⟨_,_⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hl <;> try omega
  obtain ⟨hx,hy⟩ := first_two r
  exact fun g hg => Koszul.principal hx hy hf (hg _ (hm x (by simp))) (hg _ (hm y (by simp)))

theorem next_socle {d : ℕ} (h : Parameters S d) (le : 3 ≤ d) {f a : S}
    (hf : f ≠ 0) (ha : NZ (Ideal.span {f}) a) :
    ZeroSocle (addOne (Ideal.span {f}) a) := by
  obtain ⟨l,hl,r,hm⟩ := end_seq h le
  rcases l with _|⟨z,_|⟨y,_|⟨x,_|⟨_,_⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hl <;> try omega
  rw [Weak] at r
  obtain ⟨hx,hy⟩ := first_two r.1
  have hz : NZ (addOne (Ideal.span {x}) y) z := by
    intro u hu
    have t := r.2 u
    rw [Depth.scalar,ideal,ideal,ideal,bot_sup_eq] at t
    exact t hu
  exact fun g hg => Koszul.two_cuts hx hy hz hf ha (hg _ (hm x (by simp)))
      (hg _ (hm y (by simp))) (hg _ (hm z (by simp)))

#print axioms first_socle
#print axioms next_socle
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

