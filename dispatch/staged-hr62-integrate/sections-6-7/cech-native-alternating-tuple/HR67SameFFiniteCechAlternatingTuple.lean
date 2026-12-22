import HigherReconstruction.HR67SameFFiniteCechAlternatingAt

/-! Extend one old ordered cochain to every index tuple of the same
original cover: nondegenerate tuples use their support enumeration,
degenerate tuples read zero. On an increasing tuple the value is the
original cochain entry at 9406's exact intersection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

def nativeSameFFiniteCechInjectiveTupleIndex (X : Scheme.{u}) [CompactSpace X] (n : ℕ)
    (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) (hv : Function.Injective v) :
    Intersection (nativeSameFFiniteAffineSize X) n :=
  ⟨Finset.univ.image v, by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]⟩

def nativeSameFFiniteCechInjectiveTupleEnumeration (X : Scheme.{u}) [CompactSpace X] (n : ℕ)
    (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) (hv : Function.Injective v) :
    Fin (n + 1) ≃ ↥(nativeSameFFiniteCechInjectiveTupleIndex X n v hv).val := by
  let g : Fin (n + 1) → ↥(nativeSameFFiniteCechInjectiveTupleIndex X n v hv).val := fun i =>
    ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro i j h
    exact hv (congrArg Subtype.val h)
  · intro y
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
    exact ⟨i, Subtype.ext hi⟩

variable {X : Scheme.{u}} [CompactSpace X] {n : ℕ}

def nativeSameFFiniteCechAlternatingTuple
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) :
    NativeSameFFiniteCechOSections X (Finset.univ.image v) := by
  classical
  exact if hv : Function.Injective v then
    nativeSameFFiniteCechAlternatingAt x (nativeSameFFiniteCechInjectiveTupleIndex X n v hv)
      (nativeSameFFiniteCechInjectiveTupleEnumeration X n v hv)
  else 0

theorem nativeSameFFiniteCechAlternatingTuple_of_injective
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) (hv : Function.Injective v) :
    nativeSameFFiniteCechAlternatingTuple x v =
      nativeSameFFiniteCechAlternatingAt x (nativeSameFFiniteCechInjectiveTupleIndex X n v hv)
        (nativeSameFFiniteCechInjectiveTupleEnumeration X n v hv) := by
  rw [nativeSameFFiniteCechAlternatingTuple, dif_pos hv]

theorem nativeSameFFiniteCechAlternatingTuple_of_repeat
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) (hv : ¬ Function.Injective v) :
    nativeSameFFiniteCechAlternatingTuple x v = 0 := by
  rw [nativeSameFFiniteCechAlternatingTuple, dif_neg hv]

theorem nativeSameFFiniteCechAlternatingTuple_increasing
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 1) ↪o Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteCechAlternatingTuple x (fun i => v i) =
      x ((nativeSameFFiniteCechOrderedIndexEquiv X n) v) := by
  rw [nativeSameFFiniteCechAlternatingTuple_of_injective x _ v.injective]
  let s := nativeSameFFiniteCechInjectiveTupleIndex X n (fun i => v i) v.injective
  let t := nativeSameFFiniteCechInjectiveTupleEnumeration X n (fun i => v i) v.injective
  let e := (s.val.orderIsoOfFin s.property).toEquiv
  have h : t = e := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    change v i = s.val.orderEmbOfFin s.property i
    have H : s.val.orderEmbOfFin s.property = v :=
      (nativeSameFFiniteCechOrderedIndexEquiv X n).left_inv v
    exact (congrArg (fun g : Fin (n + 1) ↪o Fin (nativeSameFFiniteAffineSize X) => g i) H).symm
  change nativeSameFFiniteCechAlternatingAt x s t = x s
  rw [h]
  exact nativeSameFFiniteCechAlternatingAt_ordered x s

#print axioms nativeSameFFiniteCechInjectiveTupleIndex
#print axioms nativeSameFFiniteCechInjectiveTupleEnumeration
#print axioms nativeSameFFiniteCechAlternatingTuple
#print axioms nativeSameFFiniteCechAlternatingTuple_of_injective
#print axioms nativeSameFFiniteCechAlternatingTuple_of_repeat
#print axioms nativeSameFFiniteCechAlternatingTuple_increasing
end HigherReconstruction.D5ActualAffine
end
