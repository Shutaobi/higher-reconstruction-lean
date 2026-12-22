import HigherReconstruction.PeifferOrdinaryPush

/-! # Transport on ordinary algebraic HH^r with the actual semilinear action -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

variable {a : Actions k C A M} {b : Actions k D B N} {φ : A ≃ₐ[k] B}
  (t : Change a b φ)
variable [SMulCommClass C k M] [SMulCommClass D k N]

variable (n : ℤ)

theorem push_space {f : List A → M} (h : f ∈ space k C A M n) :
    push t f ∈ space k D B N n := ⟨push_normal t h.1,push_pure t h.2⟩

def pushCycle : cycles a n →ₛₗ[t.centre.toRingHom] cycles b n where
  toFun x := ⟨push t x.val,push_space t n x.property.1,by
    change d b (push t x.val) = 0
    have h : d a x.val = 0 := x.property.2
    rw [←push_d,h,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (push t) _ _)
  map_smul' _ _ := Subtype.ext (map_smulₛₗ (push t) _ _)

theorem push_bound : bounds a n ≤ (bounds b n).comap (pushCycle t n) := by
  rintro x ⟨f,hf,h⟩
  exact ⟨push t f,push_space t (n-1) hf,(push_d t f).symm.trans (congrArg (push t) h)⟩

def transport : HH a n →ₛₗ[t.centre.toRingHom] HH b n :=
  (bounds a n).mapQ (bounds b n) (pushCycle t n) (push_bound t n)

theorem transport_class (x : cycles a n) :
    transport t n (classOf a n x) = classOf b n (pushCycle t n x) := rfl

theorem transport_left (x : HH a n) : transport t.inverse n (transport t n x) = x := by
  obtain ⟨g,rfl⟩ := Submodule.mkQ_surjective (bounds a n) x
  exact congrArg (classOf a n)
    (show pushCycle t.inverse n (pushCycle t n g) = g from Subtype.ext (push_left t _))

theorem transport_right (x : HH b n) : transport t n (transport t.inverse n x) = x := by
  obtain ⟨g,rfl⟩ := Submodule.mkQ_surjective (bounds b n) x
  exact congrArg (classOf b n)
    (show pushCycle t n (pushCycle t.inverse n g) = g from Subtype.ext (push_right t _))

def transportEquiv : HH a n ≃ HH b n where
  toFun := transport t n
  invFun := transport t.inverse n
  left_inv := transport_left t n
  right_inv := transport_right t n

theorem centre_action (c : C) (x : HH a n) :
    transportEquiv t n (c • x) = t.centre c • transportEquiv t n x :=
  map_smulₛₗ (transport t n) c x

#print axioms transportEquiv
#print axioms centre_action
end Ordinary
end HigherReconstruction.FixedPhi

