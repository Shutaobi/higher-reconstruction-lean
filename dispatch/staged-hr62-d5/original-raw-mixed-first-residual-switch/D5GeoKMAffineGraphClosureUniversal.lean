import D5GeoKMLocalizedActualGraphCut

/-! The affine graph kernel is the unique minimal closed subscheme
through which the fixed graph evaluates. Existence of a factorization
through a closed subscheme does not claim it is the closure: for
equality of ideals require its dense evaluation separately injective. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut

universe u v
variable {A : Type u} [CommRing A] {T : Type v} [CommRing T]

theorem closedFactor_ideal_le (f : A →+* T) (I : Ideal A) (g : A ⧸ I →+* T)
    (hg : g.comp (Ideal.Quotient.mk I) = f) : I ≤ RingHom.ker f := by
  intro x hx
  apply RingHom.mem_ker.mpr
  have hh : g (Ideal.Quotient.mk I x) = f x := DFunLike.congr_fun hg x
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero] at hh
  exact hh.symm

def closedFactor_to_cut (f : A →+* T) (I : Ideal A) (g : A ⧸ I →+* T)
    (hg : g.comp (Ideal.Quotient.mk I) = f) : A ⧸ I →+* Cut f :=
  Ideal.Quotient.lift I (cutRead f)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (closedFactor_ideal_le f I g hg hx))

theorem closedFactor_to_cut_ambient (f : A →+* T) (I : Ideal A) (g : A ⧸ I →+* T)
    (hg : g.comp (Ideal.Quotient.mk I) = f) :
    (closedFactor_to_cut f I g hg).comp (Ideal.Quotient.mk I) = cutRead f := by
  apply RingHom.ext
  intro x
  change closedFactor_to_cut f I g hg (Ideal.Quotient.mk I x) = cutRead f x
  simp only [closedFactor_to_cut, Ideal.Quotient.lift_mk]

theorem closedFactor_to_cut_dense (f : A →+* T) (I : Ideal A) (g : A ⧸ I →+* T)
    (hg : g.comp (Ideal.Quotient.mk I) = f) : f.kerLift.comp (closedFactor_to_cut f I g hg) = g := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change f.kerLift (closedFactor_to_cut f I g hg (Ideal.Quotient.mk I x)) = g (Ideal.Quotient.mk I x)
  have h : closedFactor_to_cut f I g hg (Ideal.Quotient.mk I x) = cutRead f x :=
    DFunLike.congr_fun (closedFactor_to_cut_ambient f I g hg) x
  rw [h, cutRead, RingHom.kerLift_mk]
  exact (DFunLike.congr_fun hg x).symm

theorem closedFactor_to_cut_unique (f : A →+* T) (I : Ideal A) (g : A ⧸ I →+* T)
    (hg : g.comp (Ideal.Quotient.mk I) = f) :
    ∃! h : A ⧸ I →+* Cut f, h.comp (Ideal.Quotient.mk I) = cutRead f ∧ f.kerLift.comp h = g := by
  refine ⟨closedFactor_to_cut f I g hg, ⟨closedFactor_to_cut_ambient f I g hg, closedFactor_to_cut_dense f I g hg⟩, ?_⟩
  intro h hh
  apply Ideal.Quotient.ringHom_ext
  exact hh.1.trans (closedFactor_to_cut_ambient f I g hg).symm

theorem closedFactor_ideal_eq_when_dense (f : A →+* T) (I : Ideal A) (g : A ⧸ I →+* T)
    (hg : g.comp (Ideal.Quotient.mk I) = f) (hDense : Function.Injective g) :
    I = RingHom.ker f := by
  apply le_antisymm (closedFactor_ideal_le f I g hg)
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hDense
  have h : g (Ideal.Quotient.mk I x) = f x := DFunLike.congr_fun hg x
  exact h.trans ((RingHom.mem_ker.mp hx).trans g.map_zero.symm)

#print axioms closedFactor_ideal_le
#print axioms closedFactor_to_cut_unique
#print axioms closedFactor_ideal_eq_when_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
