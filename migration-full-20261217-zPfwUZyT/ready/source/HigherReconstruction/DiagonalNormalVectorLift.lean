import HigherReconstruction.DiagonalNormalSign
import HigherReconstruction.DiagonalNormalBimodule
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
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

namespace Components
variable {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {G : ℤ → Submodule k X} {H : ℤ → Submodule k Y}

def extract (h : DirectSum.IsInternal H) (p : ℤ) : Module.End k Y :=
  (DirectSum.toModule k ℤ Y fun q => if q=p then (H q).subtype else 0).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap H) h).symm.toLinearMap

theorem extract_at (h : DirectSum.IsInternal H) (p : ℤ) {q : ℤ} {y : Y} (hy : y ∈ H q) :
    extract h p y = if q=p then y else 0 := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap H) h
  let z : H q := ⟨y,hy⟩
  let w := DirectSum.lof k ℤ (fun i => H i) q z
  have e : s w = y := DirectSum.coeLinearMap_of H q z
  change DirectSum.toModule k ℤ Y _ (s.symm y) = _
  conv_lhs => rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  split <;> rfl

theorem lift (h : (⨆ p, G p) = ⊤) (g : DirectSum.IsInternal H) (F : X →ₗ[k] Y)
    (d : ℤ) (a : ∀ {p x}, x ∈ G p → F x ∈ H (p+d)) {p : ℤ} {y : Y}
    (hy : y ∈ H (p+d)) (s : ∃ x, F x = y) : ∃ x, x ∈ G p ∧ F x = y := by
  obtain ⟨x,rfl⟩ := s
  suffices q : extract g (p+d) (F x) ∈ (G p).map F by
    rwa [extract_at _ _ hy,if_pos rfl] at q
  refine Submodule.iSup_induction G (motive:=fun z => extract g (p+d) (F z) ∈ (G p).map F)
    (show x ∈ ⨆ q, G q by rw [h];exact Submodule.mem_top) ?_ ?_ ?_
  · intro q v hv
    rw [extract_at _ _ (a hv)]
    by_cases t : q=p
    · subst q;rw [if_pos rfl];exact ⟨v,hv,rfl⟩
    · rw [if_neg (by omega)];exact Submodule.zero_mem _
  · simp
  · intro u v hu hv
    rw [map_add,map_add]
    exact Submodule.add_mem _ hu hv

theorem direct_of (h : (⨆ p, G p) = ⊤) (g : iSupIndep H)
    (F : X →ₗ[k] Y) (inj : Function.Injective F) (mem : ∀ {p x}, x ∈ G p → F x ∈ H p) :
    DirectSum.IsInternal G := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ h
  intro p
  apply Submodule.disjoint_def.mpr
  intro x hx t
  have l : (⨆ q, ⨆ (_ : q≠p), G q) ≤ (⨆ q, ⨆ (_ : q≠p), H q).comap F := by
    refine iSup_le fun q => iSup_le fun e y hy => ?_
    have r : H q ≤ ⨆ q, ⨆ (_ : q≠p), H q := le_iSup_of_le q (le_iSup_of_le e le_rfl)
    exact r (mem hy)
  apply inj
  rw [map_zero]
  exact Submodule.disjoint_def.mp (g p) _ (mem hx) (l t)

#print axioms direct_of
#print axioms extract_at
#print axioms lift
end Components
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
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

variable {M : Bimodule P X} {N : Bimodule P Y} {T : Bimodule P Z}
  {f : X →ₗ[k] Z} {h : Y →ₗ[k] Z}

theorem linear_lift (inc : ∀ x, ∃ y, h y = f x) : ∃ g : X →ₗ[k] Y, ∀ x, h (g x) = f x := by
  have hh : ∀ x, f x ∈ LinearMap.range h := inc
  let F := f.codRestrict (LinearMap.range h) hh
  obtain ⟨s,hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict
  exact ⟨s.comp F, fun x => congrArg Subtype.val (DFunLike.congr_fun hs (F x))⟩

theorem lift_part (hf : EMap M T t f) (hh : EMap N T e h) (inc : ∀ x, ∃ y, h y = f x)
    (eq : d+e=t) (p : ℤ) :
    ∃ F : M.G p →ₗ[k] N.G (d+p), ∀ x : M.G p, h (F x) = f x := by
  refine linear_lift (f:=f.comp (M.G p).subtype) (h:=h.comp (N.G (d+p)).subtype) ?_
  intro x
  obtain ⟨y,hy,ey⟩ := Components.lift N.direct.submodule_iSup_eq_top T.direct h e
    (fun {q z} hz => by rw [add_comm q e];exact hh.deg hz)
    (p:=d+p) (y:=f x) (by rw [show d+p+e=t+p by omega]; exact hf.deg x.property) (inc x)
  exact ⟨⟨y,hy⟩,ey⟩

def collect (M : Bimodule P X) (N : Bimodule P Y) (d : ℤ)
    (F : ∀ p, M.G p →ₗ[k] N.G (d+p)) : X →ₗ[k] Y :=
  (DirectSum.toModule k ℤ Y fun p => (N.G (d+p)).subtype.comp (F p)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.G) M.direct).symm.toLinearMap

theorem collect_at (F : ∀ p, M.G p →ₗ[k] N.G (d+p)) {x : X} (hx : x ∈ M.G p) :
    collect M N d F x = F p ⟨x,hx⟩ := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap M.G) M.direct
  let z : M.G p := ⟨x,hx⟩
  let w := DirectSum.lof k ℤ (fun i => M.G i) p z
  have a : s w = x := DirectSum.coeLinearMap_of M.G p z
  change DirectSum.toModule k ℤ Y _ (s.symm x) = _
  conv_lhs => rw [← a,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  rfl

theorem lift_homogeneous (hf : EMap M T t f) (hh : EMap N T e h)
    (inc : ∀ x, ∃ y, h y = f x) (eq : d+e=t) :
    ∃ g : X →ₗ[k] Y, (∀ {p x}, x ∈ M.G p → g x ∈ N.G (d+p)) ∧ (∀ x, h (g x) = f x) := by
  choose F H using lift_part hf hh inc eq
  refine ⟨collect M N d F,?_,?_⟩
  · intro p x hx
    rw [collect_at F hx]
    exact Subtype.property _
  · intro x
    refine M.all (fun z => h (collect M N d F z) = f z) x ?_ ?_ ?_
    · intro p a ha;rw [collect_at F ha,H]
    · simp
    · intro a b ha hb;rw [map_add,map_add,ha,hb,map_add]

#print axioms linear_lift
#print axioms lift_homogeneous
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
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

variable {M : Bimodule P X} {N : Bimodule P Y} {T : Bimodule P Z}
  {f g : X →ₗ[k] Y} {S : Type}

/-- The index S need not be a basis of letters; all their linear
relations are retained by the actual free extension. -/
structure Frame (M : Bimodule P X) (S : Type) where
  gen : S → X
  tag : ℤ → S → Prop
  deg : ∀ {q u}, tag q u → gen u ∈ M.G q
  full : ∀ {p : ℤ} {U : Submodule k X},
    (∀ {r q s : ℤ} {a b : A} {u : S}, a ∈ P.G r → tag q u →
      b ∈ P.G s → r+q+s=p → M.L a (M.R b (gen u)) ∈ U) → M.G p ≤ U

namespace Frame
variable (F : Frame M S)

theorem ext (h : ∀ {r a}, a ∈ P.G r → ∀ (b : A) (u : S),
    f (M.L a (M.R b (F.gen u))) = g (M.L a (M.R b (F.gen u)))) : f=g := by
  apply LinearMap.ext
  intro x
  refine M.all (fun z => f z = g z) x ?_ ?_ ?_
  · intro p z hz
    suffices H : M.G p ≤ LinearMap.ker (f-g) from sub_eq_zero.mp (H hz)
    exact F.full fun ha _ _ _ => sub_eq_zero.mpr (h ha _ _)
  · simp
  · intro z w hz hw;rw [map_add,hz,hw,map_add]

theorem hom_ext (hf : EMap M N d f) (hg : EMap M N d g)
    (h : ∀ u, f (F.gen u) = g (F.gen u)) : f=g := by
  refine F.ext fun ha b u => ?_
  rw [hf.outside ha,hg.outside ha,h u]

def Formula (d : ℤ) (N : Bimodule P Y) (f : X →ₗ[k] Y) (w : S → Y) : Prop :=
  ∀ {r a}, a ∈ P.G r → ∀ (b : A) (u : S), f (M.L a (M.R b (F.gen u))) =
    parity k (d*r) • N.L a (N.R b (w u))

variable {F}
theorem Formula.unit {w : S → Y} (h : F.Formula d N f w) (u : S) : f (F.gen u) = w u := by
  have e := h P.unit 1 u
  simpa only [M.oneL,M.oneR,N.oneL,N.oneR,mul_zero,parity,zpow_zero,one_smul] using e

theorem Formula.graded {w : S → Y} (h : F.Formula d N f w)
    (deg : ∀ {p u}, F.tag p u → w u ∈ N.G (d+p)) :
    EMap M N d f where
  deg := by
    intro p x hx
    suffices e : M.G p ≤ (N.G (d+p)).comap f from e hx
    refine F.full fun {r q s a b u} ha hu hb eq => ?_
    rw [Submodule.mem_comap,h ha]
    rw [show d+p=r+(d+q+s) by omega]
    exact Submodule.smul_mem _ _ (N.memL ha (N.memR hb (deg hu)))
  left := by
    intro p a ha
    suffices e : f.comp (M.L a) = parity k (d*p) • (N.L a).comp f from
      fun x => LinearMap.congr_fun e x
    refine F.ext fun {r b} hb c u => ?_
    rw [LinearMap.comp_apply,M.mulL,h (P.times ha hb),LinearMap.smul_apply,
      LinearMap.comp_apply,h hb,map_smul,N.mulL,smul_smul,mul_add,parity_add]
  right := by
    intro b
    suffices e : f.comp (M.R b) = (N.R b).comp f from fun x => LinearMap.congr_fun e x
    refine F.ext fun {r a} ha c u => ?_
    rw [LinearMap.comp_apply,← M.comm,M.mulR,h ha,LinearMap.comp_apply,h ha,map_smul,
      ← N.comm,N.mulR]

/-- When generators are indexed dependently, the assigned degree is
part of the index, not a claim that every generator has one degree. -/
theorem Formula.respects {w : S → Y} (h : F.Formula d N f w)
    (hf : EMap M N d f) {p : ℤ} {u : S} (hu : F.gen u ∈ M.G p) :
    w u ∈ N.G (d+p) := h.unit u ▸ hf.deg hu

def Induces (F : Frame M S) : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Module k Y] (N : Bimodule P Y) (d : ℤ) (f : X →ₗ[k] Y),
    ∃ g : X →ₗ[k] Y, F.Formula d N g (fun u => f (F.gen u))

#print axioms ext
#print axioms hom_ext
#print axioms Formula.graded
end Frame
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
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

/-- Graded projectivity against any homogeneous morphism whose image
contains that of the test map. No finite support bound on the degree. -/
def Projective (M : Bimodule P X) : Prop :=
  ∀ {Y Z : Type} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {N : Bimodule P Y} {T : Bimodule P Z} {f : X →ₗ[k] Z} {h : Y →ₗ[k] Z}
    {t e d : ℤ}, EMap M T t f → EMap N T e h →
    (∀ x, ∃ y, h y = f x) → d+e=t → 
    ∃ g : X →ₗ[k] Y, EMap M N d g ∧ (∀ x, h (g x) = f x)

theorem Frame.projective {S : Type} {M : Bimodule P X} {F : Frame M S} (a : F.Induces) :
    Projective M := by
  intro Y Z _ _ _ _ N T f h t e d hf hh inc eq
  obtain ⟨g,hg,ag⟩ := lift_homogeneous hf hh inc eq
  obtain ⟨j,hj⟩ := a N d g
  have m := hj.graded (fun hx => hg (F.deg hx))
  have b : h.comp j = f := by
    refine F.hom_ext (hh.comp m eq) hf fun u => ?_
    rw [LinearMap.comp_apply,hj.unit,ag]
  exact ⟨j,m,fun x => LinearMap.congr_fun b x⟩

#print axioms Frame.projective
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
