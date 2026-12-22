import HigherReconstruction.DiagonalNormalSign
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

/-- Internal weight and the two ordinary unrotated outer actions.
The suspended complex degree is stored in G; the resolution length is separate. -/
structure Bimodule (P : Pieces k A) (X : Type) [AddCommGroup X] [Module k X] where
  G : ℤ → Submodule k X
  direct : DirectSum.IsInternal G
  L : A →ₗ[k] X →ₗ[k] X
  R : A →ₗ[k] X →ₗ[k] X
  oneL : ∀ x, L 1 x = x
  oneR : ∀ x, R 1 x = x
  mulL : ∀ a b x, L a (L b x) = L (a*b) x
  mulR : ∀ a b x, R b (R a x) = R (a*b) x
  comm : ∀ a b x, L a (R b x) = R b (L a x)
  memL : ∀ {r p a x}, a ∈ P.G r → x ∈ G p → L a x ∈ G (r+p)
  memR : ∀ {r p a x}, a ∈ P.G r → x ∈ G p → R a x ∈ G (p+r)

def regular (P : Pieces k A) : Bimodule P A where
  G := P.G
  direct := P.direct
  L := LinearMap.mul k A
  R := (LinearMap.mul k A).flip
  oneL := one_mul
  oneR := mul_one
  mulL a b x := (mul_assoc a b x).symm
  mulR a b x := mul_assoc x a b
  comm a b x := (mul_assoc a x b).symm
  memL ha hx := P.times ha hx
  memR ha hx := P.times hx ha

structure EMap (M : Bimodule P X) (N : Bimodule P Y) (d : ℤ) (f : X →ₗ[k] Y) : Prop where
  deg : ∀ {p x}, x ∈ M.G p → f x ∈ N.G (d+p)
  left : ∀ {r a}, a ∈ P.G r → ∀ x, f (M.L a x) = parity k (d*r) • N.L a (f x)
  right : ∀ b x, f (M.R b x) = N.R b (f x)

variable {M : Bimodule P X} {N : Bimodule P Y} {T : Bimodule P Z} 
  {f g : X →ₗ[k] Y} {h : Y →ₗ[k] Z}

theorem Bimodule.all (M : Bimodule P X) (C : X → Prop) (x : X)
    (gen : ∀ p a, a ∈ M.G p → C a) (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) :
    C x :=
  Submodule.iSup_induction M.G (motive:=C) (show x ∈ ⨆ p, M.G p by
    rw [M.direct.submodule_iSup_eq_top];exact Submodule.mem_top) gen zero add

namespace EMap

theorem outside (hf : EMap M N d f) {a : A} (ha : a ∈ P.G r) (b : A) (x : X) :
    f (M.L a (M.R b x)) = parity k (d*r) • N.L a (N.R b (f x)) := by
  rw [hf.left ha,hf.right]

theorem id (M : Bimodule P X) : EMap M M 0 LinearMap.id where
  deg := by intro p x hx;simpa using hx
  left := by intro p a ha x;simp [parity]
  right := by intros;rfl

theorem zero (M : Bimodule P X) (N : Bimodule P Y) (d : ℤ) : EMap M N d 0 where
  deg := by intros;simp
  left := by intros;simp
  right := by intros;simp

theorem add (hf : EMap M N d f) (hg : EMap M N d g) : EMap M N d (f+g) where
  deg hx := Submodule.add_mem _ (hf.deg hx) (hg.deg hx)
  left := by intro r a ha x;rw [LinearMap.add_apply,hf.left ha,hg.left ha,LinearMap.add_apply,map_add,smul_add]
  right := by intro b x;rw [LinearMap.add_apply,hf.right,hg.right,LinearMap.add_apply,map_add]

theorem sub (hf : EMap M N d f) (hg : EMap M N d g) : EMap M N d (f-g) where
  deg hx := Submodule.sub_mem _ (hf.deg hx) (hg.deg hx)
  left := by intro r a ha x;rw [LinearMap.sub_apply,hf.left ha,hg.left ha,LinearMap.sub_apply,map_sub,smul_sub]
  right := by intro b x;rw [LinearMap.sub_apply,hf.right,hg.right,LinearMap.sub_apply,map_sub]

theorem smul (hf : EMap M N d f) (s : k) : EMap M N d (s • f) where
  deg hx := Submodule.smul_mem _ s (hf.deg hx)
  left := by
    intro r a ha x
    rw [LinearMap.smul_apply,hf.left ha,LinearMap.smul_apply,map_smul,smul_comm]
  right := by intro b x;rw [LinearMap.smul_apply,hf.right,LinearMap.smul_apply,map_smul]

theorem comp (hh : EMap N T e h) (hf : EMap M N d f) (w : d+e=t) :
    EMap M T t (h.comp f) where
  deg := by
    intro p x hx
    rw [LinearMap.comp_apply,show t+p=e+(d+p) by omega]
    exact hh.deg (hf.deg hx)
  left := by
    intro r a ha x
    rw [LinearMap.comp_apply,hf.left ha,map_smul,hh.left ha,smul_smul,
      ← parity_add,← add_mul,w,LinearMap.comp_apply]
  right := by intro b x;rw [LinearMap.comp_apply,hf.right,hh.right,LinearMap.comp_apply]

end EMap

def hom (M : Bimodule P X) (N : Bimodule P Y) (d : ℤ) : Submodule k (X →ₗ[k] Y) where
  carrier := {f | EMap M N d f}
  zero_mem' := EMap.zero M N d
  add_mem' := fun hf hg => EMap.add hf hg
  smul_mem' := fun s _ hf => EMap.smul hf s

#print axioms regular
#print axioms EMap.outside
#print axioms EMap.comp
#print axioms hom
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
