import HigherReconstruction.FGCompare

/-!
# Kernels commute with reduction by a module-regular element
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u

variable {S R M Y : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [AddCommGroup Y] [Module S Y]
  [Module R Y] {n : ℕ}


namespace Hyp
variable (h : Hyp S R) (t : Cut h.w M Y)
    (p : (Fin n → S) →ₗ[S] M) (hp : Function.Surjective p)
    (q : (Fin n → R) →ₗ[R] Y) (sq : ∀ v, q (h.reduced n v) = t.p (p v))

include hp sq in
theorem surj_next : Function.Surjective q := by
  intro y
  obtain ⟨x,rfl⟩ := t.onto y
  obtain ⟨v,rfl⟩ := hp x
  exact ⟨_,sq v⟩

include hp sq in
theorem syzygy : Nonempty (Cut h.w (LinearMap.ker p) (LinearMap.ker q)) := by
  let a := ((h.reduced n).comp (LinearMap.ker p).subtype).codRestrict
    ((LinearMap.ker q).restrictScalars S) (fun v => by
      change q (h.reduced n v.val) = 0
      rw [sq,show p v.val = 0 from v.property,map_zero])
  refine ⟨⟨⟨LinearMap.lsmul S _ h.w,a,?_,?_,?_⟩,fun _ => rfl⟩⟩
  · intro x y he
    exact Subtype.ext (h.cancel n (congrArg Subtype.val he))
  · intro y
    obtain ⟨x,hx⟩ := h.surj n y.val
    have hz : t.p (p x) = 0 := by rw [←sq,hx];exact y.property
    obtain ⟨m,hm⟩ := (t.exact_cut _).mp hz
    obtain ⟨u,rfl⟩ := hp m
    have he : x - h.w • u ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker,map_sub,map_smul,hm,sub_self]
    exact ⟨⟨_,he⟩,Subtype.ext (show h.reduced n (x - h.w • u) = y.val by
      rw [map_sub,map_smul,h.annihilate,sub_zero,hx])⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨u,hu⟩ := (h.kernel y.val).mp (congrArg Subtype.val hy)
      have he : u ∈ LinearMap.ker p := by
        apply t.regular
        change h.w • p u = h.w • (0:M)
        rw [←map_smul,hu,smul_zero];exact y.property
      exact ⟨⟨_,he⟩,Subtype.ext hu⟩
    · rintro ⟨u,rfl⟩
      change a (h.w • u) = 0
      rw [map_smul]
      apply Subtype.ext
      exact h.annihilate _

#print axioms surj_next
#print axioms syzygy
end Hyp
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

