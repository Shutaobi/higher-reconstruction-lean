import Mathlib.RingTheory.Localization.Away.Basic

/-! Elementary affine separation criterion for a principal overlap.
If the opposite chart supplies the inverse of the marked denominator,
the two actual images generate the overlap ring, in fact by single
products. This is useful for both tensor and categorical pushout maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPrincipalPairGeneration

universe u v w t
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {C : Type w} [CommRing C]

def PairProducts (l : A →+* C) (r : B →+* C) : Prop :=
  ∀ z : C, ∃ a : A, ∃ b : B, l a * r b = z

theorem pairProducts_swap (l : A →+* C) (r : B →+* C) (h : PairProducts l r) : PairProducts r l := by
  intro z
  obtain ⟨a, b, hb⟩ := h z
  exact ⟨b, a, (mul_comm _ _).trans hb⟩

theorem pairProducts_of_localization (l : A →+* C) (r : B →+* C) (d : A)
    (E : Localization.Away d ≃+* C)
    (hL : ∀ a : A, E (algebraMap A (Localization.Away d) a) = l a)
    (b : B) (hb : l d * r b = 1) : PairProducts l r := by
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := Localization.Away d) d (E.symm z)
  have he := congrArg E ha
  change E (E.symm z * (algebraMap A (Localization.Away d) d) ^ n) =
    E (algebraMap A (Localization.Away d) a) at he
  rw [map_mul, map_pow, RingEquiv.apply_symm_apply, hL, hL] at he
  have hinv : (l d) ^ n * (r b) ^ n = 1 := by rw [← mul_pow, hb, one_pow]
  refine ⟨a, b ^ n, ?_⟩
  rw [map_pow]
  calc
    l a * (r b) ^ n = (z * (l d) ^ n) * (r b) ^ n := congrArg (fun y : C => y * (r b) ^ n) he.symm
    _ = z * ((l d) ^ n * (r b) ^ n) := mul_assoc _ _ _
    _ = z := by rw [hinv, mul_one]

theorem pairProducts_map_surjective {S : Type t} [CommRing S] (l : A →+* C) (r : B →+* C)
    (h : PairProducts l r) (F : S →+* C) (l₀ : A →+* S) (r₀ : B →+* S)
    (hL : F.comp l₀ = l) (hR : F.comp r₀ = r) : Function.Surjective F := by
  intro z
  obtain ⟨a, b, hz⟩ := h z
  refine ⟨l₀ a * r₀ b, ?_⟩
  rw [map_mul]
  exact (congrArg₂ (· * ·) (DFunLike.congr_fun hL a) (DFunLike.congr_fun hR b)).trans hz

theorem pairProducts_ringHom_ext {S : Type t} [CommRing S] (l : A →+* C) (r : B →+* C)
    (h : PairProducts l r) (F G : C →+* S)
    (hL : F.comp l = G.comp l) (hR : F.comp r = G.comp r) : F = G := by
  apply RingHom.ext
  intro z
  obtain ⟨a, b, hz⟩ := h z
  rw [← hz, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hL a) (DFunLike.congr_fun hR b)

#print axioms pairProducts_of_localization
#print axioms pairProducts_map_surjective
#print axioms pairProducts_ringHom_ext

end HigherReconstruction.D5Contact.HROriginalPrincipalPairGeneration
