import HigherReconstruction.DiagonalWalk
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Walk
variable {p q r s n : ℤ} {x y z d u₀ v₀ : S} {A : L.Embedding M}
set_option maxHeartbeats 1100000


/-- A homogeneous cochain of Hochschild degree r; multilin is
independent in every slot after arbitrary prefixes and suffixes. -/
abbrev TermsAt (L : Table.{u,v,w} k S) (r : ℤ) :=
  ∀ {x y : S} {n : ℤ} (v : Walk L x y), v.deg + r = n → (L.hom x y).X n

def Slot (f : TermsAt L r) (v : Walk L y z) (u : Walk L x d)
    (h : v.deg + (p-1 + u.deg) + r = n) (a : (L.hom d y).X p) : (L.hom x z).X n :=
  f (v.append (.cons a u)) (by rw [deg_append,deg_cons]; exact h)

def Multilinear (f : TermsAt L r) : Prop :=
  ∀ {x y z d : S} {p n : ℤ} (v : Walk L y z) (u : Walk L x d)
    (h : v.deg + (p-1 + u.deg) + r = n),
      ∃ e : (L.hom d y).X p →ₗ[k] (L.hom x z).X n, ∀ a, Slot f v u h a = e a

def Total (A : L.Embedding M) : Prop := ∀ x y n, Function.Bijective (A.push x y n)

def Fits (A : L.Embedding M) (f : TermsAt L r) (g : TermsAt M r) : Prop :=
  ∀ {x y : S} {n : ℤ} (u : Walk L x y) (h : u.deg + r = n),
    A.push x y n (f u h) = g (u.map A) (by rw [deg_map,h])

def pull (q : Total A) (g : TermsAt M r) : TermsAt L r :=
  fun {x y n} v h => (LinearEquiv.ofBijective (A.push x y n) (q _ _ _)).symm
    (g (v.map A) (by rw [deg_map,h]))

theorem pull_fits (q : Total A) (g : TermsAt M r) : Fits A (pull q g) g := by
  intro x y n u h
  exact (LinearEquiv.ofBijective (A.push x y n) (q _ _ _)).apply_symm_apply _

theorem term_congr (f : TermsAt L r) {a b : Walk L x y} {ea : a.deg+r=n} {eb : b.deg+r=n}
    (e : a = b) : f a ea = f b eb := by subst b; rfl

theorem Fits.slot {f : TermsAt L r} {g : TermsAt M r} (t : Fits A f g)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg + (p-1 + u.deg) + r = n)
    (a : (L.hom d y).X p) :
    A.push _ _ n (Slot f v u h a) =
      Slot g (v.map A) (u.map A) (by rw [deg_map,deg_map]; exact h) (A.push d y p a) := by
  unfold Slot
  rw [t]
  apply term_congr
  rw [map_append,map_cons]

theorem Fits.linear {f : TermsAt L r} {g : TermsAt M r} (t : Fits A f g)
    (q : Total A) (hg : Multilinear g) : Multilinear f := by
  intro x y z d p n v u h
  obtain ⟨e,he⟩ := hg (p:=p) (n:=n) (v.map A) (u.map A) (by rw [deg_map,deg_map]; exact h)
  let E := LinearEquiv.ofBijective (A.push x z n) (q _ _ _)
  refine ⟨E.symm.toLinearMap.comp (e.comp (A.push d y p)),fun a => ?_⟩
  change _ = E.symm _
  exact E.eq_symm_apply.mpr ((t.slot v u h a).trans (he _))

#print axioms pull_fits
#print axioms Fits.linear
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
