import HigherReconstruction.D5GeoNormalizer

/-!
# Recognizing the deck group directly on the five axes

Fibres of the Weyl quotient are the W-orbits. For a linear map,
preserving these fibres pointwise on the base already forces
membership in W: use the five basis vectors, then the vector of ones.
Thus a linear lift of an automorphism normalizes W in both directions.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]


def orbitProduct {A : Type*} [CommRing A] (v : Vec A) := ∏ i, v i

theorem WeylMap.product {F : GL K} (hf : WeylMap F) (v : Vec K) :
    orbitProduct (F v) = orbitProduct v := by
  obtain ⟨p,ε,_,hp,he⟩ := hf
  unfold orbitProduct
  rw [← Equiv.prod_comp p (F v)]
  simp only [on_coordinates he,Finset.prod_mul_distrib,hp,one_mul]

theorem fibrewise (F : GL K)
    (h : ∀ v, ∃ w : GL K, WeylMap w ∧ w v = F v) : WeylMap F := by
  have e (i : Index) : ∃ (j : Index) (a : K), a^2 = 1 ∧ F (basis i) = a • basis j := by
    obtain ⟨w,⟨p,ε,hε,_,he⟩,hw⟩ := h (basis i)
    exact ⟨p i,ε i,hε i,hw.symm.trans (he i)⟩
  choose p ε hε he using e
  let q := Equiv.ofBijective p (Finite.injective_iff_bijective.mp
    (inject_index p ε (fun i => sign_ne (hε i)) he))
  have eq : ∀ i, F (basis i) = ε i • basis (q i) := he
  refine ⟨q,ε,hε,?_,eq⟩
  obtain ⟨w,hw,e⟩ := h 1
  have prod := hw.product 1
  rw [e,orbitProduct,← Equiv.prod_comp q (F 1)] at prod
  simpa [on_coordinates eq,orbitProduct] using prod

variable {B : Type*}

structure QuotientMap (K B : Type*) [Field K] where
  proj : Vec K → B
  onto : Function.Surjective proj
  fibres : ∀ u v, proj u = proj v ↔ ∃ w : GL K, WeylMap w ∧ w u = v
  dilation : K → B → B
  homogeneous : ∀ s v, proj (s • v) = dilation s (proj v)

namespace QuotientMap
variable (Q : QuotientMap K B)

theorem zero_fibre {v : Vec K} (h : Q.proj v = Q.proj 0) : v = 0 := by
  obtain ⟨w,_,e⟩ := (Q.fibres _ _).mp h
  exact w.injective (e.trans (map_zero w).symm)

theorem scales {s : K} (h : s ≠ 0) : Function.Injective (Q.dilation s) := by
  rintro u v hu
  obtain ⟨x,rfl⟩ := Q.onto u
  obtain ⟨y,rfl⟩ := Q.onto v
  rw [← Q.homogeneous,← Q.homogeneous] at hu
  obtain ⟨w,hw,e⟩ := (Q.fibres _ _).mp hu
  rw [map_smul] at e
  exact (Q.fibres _ _).mpr ⟨w,hw,smul_right_injective _ h e⟩

theorem invariant (w : GL K) (hw : WeylMap w) (v : Vec K) : Q.proj (w v) = Q.proj v :=
  ((Q.fibres _ _).mpr ⟨w,hw,rfl⟩).symm

theorem lift_normalizes (ρ : B ≃ B) (L : GL K) (h : ∀ v, Q.proj (L v) = ρ (Q.proj v)) :
    Normalizes L := by
  constructor
  · intro w hw
    refine fibrewise _ (fun v => (Q.fibres _ _).mp ?_)
    obtain ⟨u,rfl⟩ := L.surjective v
    rw [conj_on,h,h,Q.invariant w hw]
  · intro w hw
    refine fibrewise _ (fun v => (Q.fibres _ _).mp ?_)
    apply ρ.injective
    rw [← h,← h,conj_apply,LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply,Q.invariant w hw]

end QuotientMap

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
