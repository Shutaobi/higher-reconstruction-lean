import HigherReconstruction.GVInverse

/-!
# The opposite matrix presents the actual kernel of the reduced free cover
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000

variable {f : S}

variable {N : Type u} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]



namespace Frame
variable (U : Frame F M) (V : Frame F.turn N)

/-- The kernel of the actual finite free R-presentation of M. -/
abbrev syz := LinearMap.range U.dual.a

def cover : Slice R U.syz (Fin n → R) M := U.dual.left

def syzMap : (Fin m → S) →ₗ[S] U.syz :=
  (U.dual.a.rangeRestrict.restrictScalars S).comp (h.reduced m)

theorem syzMap_onto : Function.Surjective U.syzMap := by
  intro x
  obtain ⟨v,rfl⟩ := U.dual.range_onto x
  obtain ⟨w,rfl⟩ := h.surj m v
  exact ⟨w,rfl⟩

theorem syzMap_kernel (x : Fin m → S) :
    U.syzMap x = 0 ↔ ∃ w : Fin n → S, F.d₀ w = x := by
  have j (y : Fin n → S) : U.dual.j (U.e.p y) = h.reduced m (F.d₀ y) :=
    U.dual.jp y
  constructor
  · intro hx
    have hz : U.dual.a (h.reduced m x) = 0 := congrArg Subtype.val hx
    obtain ⟨z,hz'⟩ := (U.dual.a_exact _).mp hz
    obtain ⟨y,rfl⟩ := U.e.onto z
    rw [j] at hz'
    have hk : h.reduced m (x - F.d₀ y) = 0 := by rw [map_sub,hz',sub_self]
    obtain ⟨v,hv⟩ := (h.kernel _).mp hk
    exact ⟨y + F.d₁ v,by rw [map_add,F.d₀₁,hv,add_sub_cancel]⟩
  · rintro ⟨w,rfl⟩
    exact Subtype.ext ((U.dual.a_exact _).mpr ⟨_,j w⟩)

def opposite : Frame F.turn U.syz where
  e := ⟨F.d₀,U.syzMap,F.d₀_inj h.reg,U.syzMap_onto,U.syzMap_kernel⟩
  first := rfl

#print axioms cover
#print axioms opposite

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

