import HigherReconstruction.PeifferResidue
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
namespace HigherReconstruction.ResidueDual

open PowerSeries
open scoped BigOperators

open scoped TensorProduct

variable {k : Type*} [Field k]

variable {B : Type*} [AddCommGroup B] [Module (O k) B]

abbrev Localized (k : Type*) [Field k] (B : Type*) [AddCommGroup B] [Module (O k) B] :=
  L k ⊗[O k] B

def lattice : B →ₗ[O k] Localized k B := TensorProduct.mk _ _ _ 1

abbrev Principal (k : Type*) [Field k] (B : Type*) [AddCommGroup B] [Module (O k) B] :=
  Localized k B ⧸ LinearMap.range (lattice (k := k) (B := B))

def principal : Localized k B →ₗ[O k] Principal k B :=
  (LinearMap.range (lattice (k := k) (B := B))).mkQ

theorem principal_surj : Function.Surjective (principal (k := k) (B := B)) :=
  Submodule.mkQ_surjective _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (O k) B)

def lCoords : Localized k B ≃ₗ[O k] (ι → L k) :=
  (TensorProduct.equivFinsuppOfBasisRight (M := L k) b).trans
    (Finsupp.linearEquivFunOnFinite (O k) (L k) ι)

theorem lCoords_pure (l : L k) (x : B) (i : ι) :
    lCoords b (l ⊗ₜ[O k] x) i = b.repr x i • l :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b l x i

theorem lCoords_lattice (x : B) (i : ι) :
    lCoords b ((lattice (k := k)) x) i = algebraMap (O k) (L k) (b.repr x i) := by
  change lCoords b ((1 : L k) ⊗ₜ[O k] x) i = _
  rw [lCoords_pure,Algebra.smul_def,mul_one]

def pCoords0 : Localized k B →ₗ[O k] (ι → P k) :=
  ((part (k := k)).compLeft ι).comp (lCoords b).toLinearMap

theorem pCoords0_eq (x : Localized k B) (i : ι) :
    pCoords0 b x i = part (k := k) (lCoords b x i) := rfl

theorem pCoords0_exact (x : Localized k B) :
    pCoords0 b x = 0 ↔ x ∈ LinearMap.range (lattice (k := k) (B := B)) := by
  constructor
  · intro hx
    have hi (i : ι) : ∃ u : O k, algebraMap (O k) (L k) u = lCoords b x i := by
      apply (Submodule.Quotient.mk_eq_zero (regular k)).mp
      exact congrFun hx i
    let u (i : ι) := Classical.choose (hi i)
    let e := b.repr.trans (Finsupp.linearEquivFunOnFinite (O k) (O k) ι)
    refine ⟨e.symm u, (lCoords b).injective ?_⟩
    funext i
    rw [lCoords_lattice]
    have he : b.repr (e.symm u) i = u i := congrFun (e.apply_symm_apply u) i
    rw [he]
    exact Classical.choose_spec (hi i)
  · rintro ⟨u,rfl⟩
    funext i
    rw [pCoords0_eq,lCoords_lattice,part_of_series]
    rfl

theorem pCoords0_surj : Function.Surjective (pCoords0 b) := by
  intro f
  let x (i : ι) := Classical.choose ((regular k).mkQ_surjective (f i))
  refine ⟨(lCoords b).symm x,?_⟩
  funext i
  rw [pCoords0_eq,LinearEquiv.apply_symm_apply]
  exact Classical.choose_spec ((regular k).mkQ_surjective (f i))

def pCoordsMap : Principal k B →ₗ[O k] (ι → P k) :=
  (LinearMap.range (lattice (k := k) (B := B))).liftQ (pCoords0 b)
    (fun u hu => (pCoords0_exact b u).mpr hu)

theorem pCoordsMap_principal (x : Localized k B) :
    pCoordsMap b (principal (k := k) x) = pCoords0 b x := rfl

theorem pCoordsMap_bij : Function.Bijective (pCoordsMap b) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z h
    obtain ⟨x,rfl⟩ := principal_surj z
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((pCoords0_exact b x).mp h)
  · intro z
    obtain ⟨x,rfl⟩ := pCoords0_surj b z
    exact ⟨principal (k := k) x,pCoordsMap_principal b x⟩

/-- Coordinates of the true finite free localization quotient, not
a chosen isomorphism of its abstract principal parts. -/
def pCoords : Principal k B ≃ₗ[O k] (ι → P k) :=
  LinearEquiv.ofBijective (pCoordsMap b) (pCoordsMap_bij b)

theorem pCoords_principal_pure (l : L k) (x : B) (i : ι) :
    pCoords b (principal (k := k) (l ⊗ₜ[O k] x)) i = b.repr x i • part (k := k) l := by
  change pCoords0 b (l ⊗ₜ[O k] x) i = _
  rw [pCoords0_eq,lCoords_pure,map_smul]

end HigherReconstruction.ResidueDual
end

noncomputable section
namespace HigherReconstruction.ResidueDual

open PowerSeries
open scoped BigOperators

variable {k : Type*} [Field k]


open scoped TensorProduct

variable {B : Type*} [AddCommGroup B] [Module (O k) B]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (O k) B)

def pAt (i : ι) : Principal k B →ₗ[k] P k :=
  ((LinearMap.proj i).comp (pCoords b).toLinearMap).restrictScalars k

def finitePair (f : B →ₗ[O k] O k) : Principal k B →ₗ[k] k :=
  ∑ i, (pairing (k := k) (f (b i))).comp (pAt b i)

theorem finitePair_apply (f : B →ₗ[O k] O k) (z : Principal k B) :
    finitePair b f z = ∑ i, residue (k := k) (f (b i) • pCoords b z i) := by
  rw [finitePair,LinearMap.sum_apply]
  rfl

/-- This is the manuscript's coefficient-of-t⁻¹ formula on the actual
localized representative l ⊗ x. In particular it proves independence
of the chosen finite free basis in the definition. -/
theorem finitePair_pure (f : B →ₗ[O k] O k) (l : L k) (x : B) :
    finitePair b f (principal (k := k) (l ⊗ₜ[O k] x)) =
      residue (k := k) (f x • part (k := k) l) := by
  rw [finitePair_apply]
  simp only [pCoords_principal_pure]
  calc
    _ = ∑ i, residue (k := k) ((b.repr x i * f (b i)) • part (k := k) l) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul,mul_comm]
    _ = residue (k := k) ((∑ i, b.repr x i * f (b i)) • part (k := k) l) := by
      rw [Finset.sum_smul,map_sum]
    _ = _ := by
      have hs := congrArg f (b.sum_repr x)
      have h : ∑ i, b.repr x i * f (b i) = f x := by
        simpa only [map_sum,map_smul,smul_eq_mul] using hs
      rw [h]

theorem finitePair_independent {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Module.Basis κ (O k) B) (f : B →ₗ[O k] O k) :
    finitePair b f = finitePair c f := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := principal_surj z
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l x => rw [finitePair_pure,finitePair_pure]
  | add x y xh yh => rw [map_add,map_add,map_add,xh,yh]

def pIn (i : ι) : P k →ₗ[O k] Principal k B :=
  (pCoords b).symm.toLinearMap.comp (LinearMap.single (O k) (fun _ : ι => P k) i)

theorem pIn_part (i : ι) (l : L k) :
    pIn b i (part (k := k) l) = principal (k := k) (l ⊗ₜ[O k] b i) := by
  apply (pCoords b).injective
  funext j
  change pCoords b ((pCoords b).symm (Pi.single i (part (k := k) l))) j = _
  rw [LinearEquiv.apply_symm_apply,pCoords_principal_pure,b.repr_self_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h]

theorem pIn_sum (z : Principal k B) : (∑ i, pIn b i (pCoords b z i)) = z := by
  apply (pCoords b).injective
  funext j
  rw [map_sum]
  change (∑ i, pCoords b ((pCoords b).symm (Pi.single i (pCoords b z i)))) j = _
  simp only [LinearEquiv.apply_symm_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    exact Pi.single_eq_of_ne (Ne.symm h) _
  · simp

theorem finitePair_pIn (f : B →ₗ[O k] O k) (i : ι) (v : P k) :
    finitePair b f (pIn b i v) = pairing (k := k) (f (b i)) v := by
  obtain ⟨l,rfl⟩ := (regular k).mkQ_surjective v
  change finitePair b f (pIn b i (part (k := k) l)) =
    pairing (k := k) (f (b i)) (part (k := k) l)
  rw [pIn_part,finitePair_pure,pairing_apply]

def finitePairLinear : (B →ₗ[O k] O k) →ₗ[k] (Principal k B →ₗ[k] k) where
  toFun := finitePair b
  map_add' f g := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,finitePair_apply, add_smul,map_add,Finset.sum_add_distrib]
  map_smul' r f := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,finitePair_apply,smul_assoc,map_smul,
      Finset.smul_sum,RingHom.id_apply]

theorem finitePair_bijective : Function.Bijective (finitePairLinear b) := by
  constructor
  · intro f g h
    apply b.ext
    intro i
    apply pairing_bijective.injective
    apply LinearMap.ext
    intro u
    rw [← finitePair_pIn b f, ← finitePair_pIn b g]
    exact LinearMap.congr_fun h (pIn b i u)
  · intro f
    let restrictions (i : ι) := f.comp ((pIn b i).restrictScalars k)
    let coeffs (i : ι) : O k := (residueEquiv (k := k)).symm (restrictions i)
    let g₀ := b.constr (O k) coeffs
    have hb (i : ι) : g₀ (b i) = coeffs i := b.constr_basis (O k) coeffs i
    have hi (i : ι) (u : P k) : finitePair b g₀ (pIn b i u) = f (pIn b i u) := by
      rw [finitePair_pIn,hb]
      exact LinearMap.congr_fun ((residueEquiv (k := k)).apply_symm_apply (restrictions i)) u
    refine ⟨g₀,LinearMap.ext ?_⟩
    intro z
    change finitePair b g₀ z = f z
    have hz := pIn_sum b z
    conv_lhs => rw [← hz]
    conv_rhs => rw [← hz]
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => hi i _)

/-- Explicit finite-free residue equivalence for the full k-linear dual
of L⊗ₒB / B. It is independent of the basis. -/
def finiteEquiv : (B →ₗ[O k] O k) ≃ₗ[k] (Principal k B →ₗ[k] k) :=
  LinearEquiv.ofBijective (finitePairLinear b) (finitePair_bijective b)

theorem finiteEquiv_apply (f : B →ₗ[O k] O k) (x : Principal k B) :
    finiteEquiv b f x = finitePair b f x := rfl

end HigherReconstruction.ResidueDual
end

noncomputable section
namespace HigherReconstruction.ResidueDual

open PowerSeries
open scoped BigOperators

variable {k : Type*} [Field k]


open scoped TensorProduct

variable {B C : Type*} [AddCommGroup B] [Module (O k) B]
  [AddCommGroup C] [Module (O k) C]

def onLocalized (f : B →ₗ[O k] C) : Localized k B →ₗ[O k] Localized k C :=
  TensorProduct.map (LinearMap.id : L k →ₗ[O k] L k) f

theorem onLocalized_pure (f : B →ₗ[O k] C) (l : L k) (x : B) :
    onLocalized f (l ⊗ₜ[O k] x) = l ⊗ₜ[O k] f x :=
  TensorProduct.map_tmul _ _ _ _

theorem onLocalized_lattice (f : B →ₗ[O k] C) (x : B) :
    onLocalized f (lattice (k := k) x) = lattice (k := k) (f x) :=
  onLocalized_pure f 1 x

theorem principal_zero_lattice (x : B) : principal (k := k) (lattice (k := k) x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

def onPrincipal (f : B →ₗ[O k] C) : Principal k B →ₗ[O k] Principal k C :=
  (LinearMap.range (lattice (k := k) (B := B))).liftQ
    ((principal (k := k)).comp (onLocalized f)) (by
      rintro _ ⟨x,rfl⟩
      change principal (k := k) (onLocalized f (lattice (k := k) x)) = 0
      rw [onLocalized_lattice,principal_zero_lattice])

theorem onPrincipal_of (f : B →ₗ[O k] C) (x : Localized k B) :
    onPrincipal f (principal (k := k) x) = principal (k := k) (onLocalized f x) := rfl

theorem onPrincipal_pure (f : B →ₗ[O k] C) (l : L k) (x : B) :
    onPrincipal f (principal (k := k) (l ⊗ₜ[O k] x)) =
      principal (k := k) (l ⊗ₜ[O k] f x) := by
  rw [onPrincipal_of,onLocalized_pure]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis ι (O k) B) (c : Module.Basis κ (O k) C)

/-- Actual residue duality is contravariantly natural, with no geometric
pairing assumed. Multiplication maps give the two opposite bimodule actions. -/
theorem finitePair_natural (u : B →ₗ[O k] C) (f : C →ₗ[O k] O k) :
    (finitePair c f).comp ((onPrincipal u).restrictScalars k) = finitePair b (f.comp u) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := principal_surj x
  change finitePair c f (onPrincipal u (principal (k := k) z)) =
    finitePair b (f.comp u) (principal (k := k) z)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul l x => rw [onPrincipal_pure,finitePair_pure,finitePair_pure]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]

omit [Fintype κ] [DecidableEq κ] in
theorem finitePair_smulO (r : O k) (f : B →ₗ[O k] O k) (z : Principal k B) :
    finitePair b (r • f) z = finitePair b f (r • z) := by
  rw [finitePair_apply,finitePair_apply,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_smul,smul_eq_mul]
  rw [mul_comm r]

end HigherReconstruction.ResidueDual
end

#print axioms HigherReconstruction.ResidueDual.lCoords
#print axioms HigherReconstruction.ResidueDual.pCoords0_exact
#print axioms HigherReconstruction.ResidueDual.pCoordsMap_bij
#print axioms HigherReconstruction.ResidueDual.pCoords
#print axioms HigherReconstruction.ResidueDual.pCoords_principal_pure
#print axioms HigherReconstruction.ResidueDual.finitePair_pure
#print axioms HigherReconstruction.ResidueDual.finitePair_independent
#print axioms HigherReconstruction.ResidueDual.finitePair_bijective
#print axioms HigherReconstruction.ResidueDual.finiteEquiv
#print axioms HigherReconstruction.ResidueDual.onPrincipal
#print axioms HigherReconstruction.ResidueDual.onPrincipal_pure
#print axioms HigherReconstruction.ResidueDual.finitePair_natural
#print axioms HigherReconstruction.ResidueDual.finitePair_smulO
