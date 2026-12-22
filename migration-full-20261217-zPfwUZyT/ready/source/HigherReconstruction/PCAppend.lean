import HigherReconstruction.CompletedBarAugmentedCone

/-!
# Attaching a common degree-zero target preserves the comparison

Write the attached complex with the h-word convention: degree 0 is L,
degree −(n+1) is X_n and its faces retain their signs. It is the usual
cone up to the alternating change of signs on shifted terms. The proof
below works directly in these coordinates.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Append
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
universe u
variable {k : Type u} [CommRing k] (L : Type u) [AddCommGroup L] [Module k L]
variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]

def Term : ℕ → Type u
  | 0 => L
  | q+1 => X q

instance additive (q : ℕ) : AddCommGroup (Term L X q) := by
  cases q <;> unfold Term <;> infer_instance

instance scalar (q : ℕ) : Module k (Term L X q) := by
  cases q <;> unfold Term <;> infer_instance

variable {L X} {Y : ℕ → Type u} [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
variable (d : ∀ q, X (q+1) →ₗ[k] X q) (a : X 0 →ₗ[k] L)

def differential : ∀ q, Term L X (q+1) →ₗ[k] Term L X q
  | 0 => a
  | q+1 => d q

theorem square (ha : ∀ x, a (d 0 x) = 0) (hd : ∀ q x, d q (d (q+1) x) = 0)
    (q : ℕ) (x : Term L X (q+2)) :
    differential d a q (differential d a (q+1) x) = 0 := by
  cases q with
  | zero => exact ha x
  | succ q => exact hd q x

variable {d} {d' : ∀ q, Y (q+1) →ₗ[k] Y q} (b : Y 0 →ₗ[k] L)
variable (f : ChainMap X Y d d') (h : ∀ x, b (f.f 0 x) = a x)

def extend (f : ChainMap X Y d d') (h : ∀ x, b (f.f 0 x) = a x) : ChainMap (Term L X) (Term L Y) (differential d a) (differential d' b) where
  f := fun
    | 0 => LinearMap.id
    | n+1 => f.f n
  comm n x := by
    cases n with
    | zero => exact (h x).symm
    | succ n => exact f.comm n x

theorem cone_top : Function.Surjective (coneD (extend a b f h) 0) := by
  intro z
  change L at z
  exact ⟨(z,0),show z + b 0 = z by rw [map_zero,add_zero]⟩

theorem cone_first (hb : ∀ x, b (d' 0 x) = 0)
    (hr : Acyclic (Cone X Y) (coneD f)) :
    Function.Exact (coneD (extend a b f h) 1) (coneD (extend a b f h) 0) := by
  intro z
  change L × Y 0 at z
  obtain ⟨l,y⟩ := z
  constructor
  · intro hz
    change l + b y = 0 at hz
    obtain ⟨⟨x,y'⟩,hy⟩ := hr.top y
    rw [coneD_zero] at hy
    have he := congrArg b hy
    rw [map_add,h,hb,add_zero] at he
    exact ⟨(x,y'),Prod.ext (congrArg Neg.neg he |>.trans (eq_neg_of_add_eq_zero_left hz).symm) hy⟩
  · rintro ⟨w,hw⟩
    change X 0 × Y 1 at w
    obtain ⟨x,y'⟩ := w
    have hl : -a x = l := congrArg Prod.fst hw
    have hy : f.f 0 x + d' 0 y' = y := congrArg Prod.snd hw
    change l + b y = 0
    rw [← hl,← hy,map_add,h,hb,add_zero,neg_add_cancel]

theorem cone_second (ha : ∀ x, a (d 0 x) = 0)
    (hr : Acyclic (Cone X Y) (coneD f)) :
    Function.Exact (coneD (extend a b f h) 2) (coneD (extend a b f h) 1) := by
  intro z
  change X 0 × Y 1 at z
  obtain ⟨x,y⟩ := z
  constructor
  · intro hz
    have hv : f.f 0 x + d' 0 y = 0 := congrArg Prod.snd hz
    exact (hr.step 0 (x,y)).mp hv
  · rintro ⟨z,hz⟩
    change X 1 × Y 2 at z
    obtain ⟨u,v⟩ := z
    have hx : -d 0 u = x := congrArg Prod.fst hz
    have hy : f.f 0 x + d' 0 y = 0 := (hr.step 0 (x,y)).mpr ⟨(u,v),hz⟩
    exact Prod.ext (show -a x = 0 by rw [← hx,map_neg,ha,neg_zero,neg_zero]) hy

theorem cone_exact (ha : ∀ x, a (d 0 x) = 0) (hb : ∀ x, b (d' 0 x) = 0)
    (hr : Acyclic (Cone X Y) (coneD f)) :
    Acyclic (Cone (Term L X) (Term L Y)) (coneD (extend a b f h)) where
  top := cone_top a b f h
  step n := by
    cases n with
    | zero => exact cone_first a b f h hb hr
    | succ n =>
      cases n with
      | zero => exact cone_second a b f h ha hr
      | succ n => exact hr.step (n+1)

theorem induced_bijective (ha : ∀ x, a (d 0 x) = 0) (hb : ∀ x, b (d' 0 x) = 0)
    (hr : Acyclic (Cone X Y) (coneD f)) (q : ℕ) :
    Function.Bijective (cohomMap (extend a b f h) q) :=
  cohom_bijective_of_cone _ (cone_exact a b f h ha hb hr) q

#print axioms square
#print axioms extend
#print axioms cone_exact
#print axioms induced_bijective
end HigherReconstruction.PCTensor.Append

