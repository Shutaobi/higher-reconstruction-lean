import HigherReconstruction.KDCorner

/-! The (2,4)-degree relation in the kernel of the prescribed even-cokernel
projection. Coordinate-free in each exterior degree; `present` spells out the
odd differential of the SAME projection π. No contractible cone, rank-1/4/7
exactness, or comparison between ΓN and Γk is an input. -/
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.FiniteQuotient
namespace PVKernel147
universe u
variable {R E₁ E₂ E₃ E₄ N : Type u} [CommRing R]
  [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
  [AddCommGroup E₃] [Module R E₃] [AddCommGroup E₄] [Module R E₄]
  [AddCommGroup N] [Module R N]

/-- h(q,r) is the class [(0,q,r)] in the actual kernel. -/
def originalPVDegrees24ToKernel22 (m : Ideal R)
    (π : (R × (E₂ × E₄)) →ₗ[R] N) (u : N →ₗ[R] R ⧸ m)
    (vac : ∀ p q r, u (π (p,q,r)) = Ideal.Quotient.mk m p) :
    (E₂ × E₄) →ₗ[R] ↥(LinearMap.ker u) :=
  (π.comp (LinearMap.inr R R (E₂ × E₄))).codRestrict (LinearMap.ker u) (by
    intro w
    change u (π (0,w)) = 0
    exact (vac 0 w.1 w.2).trans (map_zero _))

/-- Stream the literal PV presentation into its rank 1→4→7 kernel resolution.
`cycles` is supplied by the nonflat H₁ result, not by reducing an exact complex.
The last two identities for s are wedge-square and the rank-four top identity. -/
theorem originalPVKernelDegrees14722 (m : Ideal R)
    (d₁ : E₁ →ₗ[R] R) (d₂ : E₂ →ₗ[R] E₁) (d₃ : E₃ →ₗ[R] E₂) (d₄ : E₄ →ₗ[R] E₃)
    (s₁ : E₁ →ₗ[R] E₂) (s₂ : E₂ →ₗ[R] E₃) (s₃ : E₃ →ₗ[R] E₄) (a : E₁)
    (π : (R × (E₂ × E₄)) →ₗ[R] N) (u : N →ₗ[R] R ⧸ m)
    (ontoπ : Function.Surjective π)
    (vac : ∀ p q r, u (π (p,q,r)) = Ideal.Quotient.mk m p)
    (present : ∀ p q r, π (p,q,r) = 0 ↔
      ∃ v w, d₁ v = p ∧ s₁ v + d₃ w = q ∧ s₃ w = r)
    (coords : ∀ p ∈ m, ∃ v, d₁ v = p)
    (cycles : ∀ v, d₁ v = 0 → ∃ (y : E₂) (l : R), v = d₂ y + l • a)
    (aSquare : s₁ a = 0) (anti : ∀ y, s₁ (d₂ y) = -(d₃ (s₂ y)))
    (square : ∀ y, s₃ (s₂ y) = 0) (top : ∀ w, s₃ (d₄ w) = 0)
    (e₄₃ : Function.Exact d₄ d₃) :
    Function.Surjective (originalPVDegrees24ToKernel22 m π u vac) ∧
    Function.Exact (d₃.prod s₃) (originalPVDegrees24ToKernel22 m π u vac) ∧
    Function.Exact d₄ (d₃.prod s₃) := by
  have boundary (v : E₁) (w : E₃) : π (d₁ v,s₁ v + d₃ w,s₃ w) = 0 :=
    (present _ _ _).mpr ⟨v,w,rfl,rfl,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro t
    obtain ⟨⟨p,q,r⟩,hp⟩ := ontoπ t.val
    have hm : p ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp
      ((vac p q r).symm.trans ((congrArg (fun n => u n) hp).trans t.property))
    obtain ⟨v,hv⟩ := coords p hm
    have cut : π (d₁ v,s₁ v,(0:E₄)) = 0 := by
      simpa only [map_zero,add_zero] using boundary v 0
    refine ⟨(q - s₁ v,r),Subtype.ext ?_⟩
    change π (0,q - s₁ v,r) = t.val
    have decomp : ((0:R),q - s₁ v,r) = (p,q,r) - (d₁ v,s₁ v,(0:E₄)) := by
      apply Prod.ext
      · change 0 = p - d₁ v
        rw [hv,sub_self]
      · apply Prod.ext
        · rfl
        · exact (sub_zero r).symm
    rw [decomp,map_sub,cut,sub_zero,hp]
  · intro z
    constructor
    · intro hz
      have h : π (0,z.1,z.2) = 0 := congrArg Subtype.val hz
      obtain ⟨v,w,hv,hw₂,hw₄⟩ := (present _ _ _).mp h
      obtain ⟨m₂,l,h₂⟩ := cycles v hv
      have sv : s₁ v = -(d₃ (s₂ m₂)) := by
        rw [h₂,map_add,map_smul,aSquare,smul_zero,add_zero,anti]
      refine ⟨w - s₂ m₂,Prod.ext ?_ ?_⟩
      · change d₃ (w - s₂ m₂) = z.1
        calc
          _ = d₃ w - d₃ (s₂ m₂) := map_sub _ _ _
          _ = -(d₃ (s₂ m₂)) + d₃ w := (sub_eq_add_neg _ _).trans (add_comm _ _)
          _ = s₁ v + d₃ w := congrArg (fun t => t + d₃ w) sv.symm
          _ = _ := hw₂
      · change s₃ (w - s₂ m₂) = z.2
        rw [map_sub,square,sub_zero,hw₄]
    · rintro ⟨w,rfl⟩
      apply Subtype.ext
      change π (0,d₃ w,s₃ w) = 0
      simpa only [map_zero, zero_add] using boundary 0 w
  · intro z
    constructor
    · intro hz
      exact (e₄₃ z).mp (congrArg Prod.fst hz)
    · rintro ⟨w,rfl⟩
      exact Prod.ext (e₄₃.apply_apply_eq_zero w) (top w)

end PVKernel147
end HigherReconstruction.FiniteQuotient
#print axioms HigherReconstruction.FiniteQuotient.PVKernel147.originalPVKernelDegrees14722
