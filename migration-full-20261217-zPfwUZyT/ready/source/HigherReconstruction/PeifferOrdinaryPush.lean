import HigherReconstruction.PeifferOrdinaryCohomology

/-! # The literal φ# formula is a semilinear chain isomorphism in every degree -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

variable {a : Actions k C A M} {b : Actions k D B N} {φ : A ≃ₐ[k] B}
  (t : Change a b φ)

def push : (List A → M) →ₛₗ[t.centre.toRingHom] (List B → N) where
  toFun f l := t.coeff.e (f (l.map φ.symm))
  map_add' _ _ := funext fun _ => map_add t.coeff.e _ _
  map_smul' c _ := funext fun _ => t.ccomm c _

theorem push_apply (f : List A → M) (l : List B) :
    push t f l = t.coeff.e (f (l.map φ.symm)) := rfl

theorem push_left (f : List A → M) : push t.inverse (push t f) = f := by
  funext l
  change t.coeff.e.symm (t.coeff.e (f ((l.map φ).map φ.symm))) = _
  simp [List.map_map,Function.comp_def]

theorem push_right (f : List B → N) : push t (push t.inverse f) = f := by
  funext l
  change t.coeff.e (t.coeff.e.symm (f ((l.map φ.symm).map φ))) = _
  simp [List.map_map,Function.comp_def]

theorem left_map (x : A) (m : M) :
    t.coeff.e (a.L x m) = b.L (φ x) (t.coeff.e m) := t.coeff.left x m

theorem right_map (m : M) (x : A) :
    t.coeff.e (a.R m x) = b.R (t.coeff.e m) (φ x) := t.coeff.right m x

theorem push_rest (f : List A → M) (y : B) (l : List B) :
    push t (rest a f (φ.symm y)) l = rest b (push t f) y l := by
  induction l generalizing f y with
  | nil => simp only [push_apply,List.map_nil,rest,right_map,AlgEquiv.apply_symm_apply]
  | cons z l ih =>
    have u := ih (fun w => f (φ.symm y::w)) z
    simp only [push_apply,List.map_cons,rest,map_sub,map_mul] at u ⊢
    rw [u]
    rfl

theorem push_d (f : List A → M) : push t (d a f) = d b (push t f) := by
  funext l
  change push t (delta a f) l = delta b (push t f) l
  cases l with
  | nil => simp only [push_apply,List.map_nil,delta,map_zero]
  | cons y l =>
    have u := push_rest t f y l
    simp only [push_apply,List.map_cons,delta,map_sub,left_map,AlgEquiv.apply_symm_apply] at u ⊢
    rw [u]

theorem push_normal {f : List A → M} (h : Normal k f) : Normal k (push t f) := by
  constructor <;> intros <;>
    simp only [push_apply,List.map_append,List.map_cons,map_add,map_smul,map_one,
      h.add,h.smul,h.one,map_zero,t.kcomm]

theorem push_pure {f : List A → M} {n : ℤ} (h : Pure n f) :
    Pure n (push t f) := by
  intro l hl
  rw [push_apply,h (l.map φ.symm) (by simpa only [List.length_map] using hl),map_zero]

#print axioms push_d
#print axioms push_normal
#print axioms push_pure
end Ordinary
end HigherReconstruction.FixedPhi

