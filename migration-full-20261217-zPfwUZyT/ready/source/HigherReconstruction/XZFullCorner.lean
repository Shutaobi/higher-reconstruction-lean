import HigherReconstruction.XZStabilization
import HigherReconstruction.AbsoluteOddHom

/-!
# The literal full corner P End(K) P

All terms are integer-indexed maps satisfying the period relation.
P is the explicit full, closed projector −u⁻¹c₂c₁. The identification
with the rank 2|2 calculation is proved on maps, products and signed
differentials, rather than inferred from the dimensions of cohomology.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.XZ
universe u
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

abbrev Graded (R : Type u) [CommRing R] := ℤ → Four R →ₗ[R] Four R
def matAt (M : Blocks R) (j : ℤ) : Four R := if j%2=0 then M.1 else M.2

def embed (r : ℤ) (M : Blocks R) : Graded R := fun j =>
  (includeL (j+r)).comp ((actLinear (matAt M j)).comp (projectL j))

theorem embed_apply (r : ℤ) (M : Blocks R) (j : ℤ) (v : Four R) :
    embed r M j v = includeL (j+r) (act (matAt M j) (projectL j v)) := rfl

def compress (r : ℤ) (F : Graded R) (j : ℤ) : Pair R →ₗ[R] Pair R :=
  (projectL (j+r)).comp ((F j).comp (includeL j))

def cut (r : ℤ) (F : Graded R) : Graded R := fun j =>
  (projector (j+r)).comp ((F j).comp (projector j))

structure IsCorner (r : ℤ) (F : Graded R) : Prop where
  periodic : ∀ j, F (j+2) = F j
  projected : cut r F = F

def compose (s : ℤ) (F G : Graded R) : Graded R := fun j => (F (j+s)).comp (G j)
def delta (x z y : R) (r : ℤ) (F : Graded R) : Graded R :=
  if r%2=0 then compose r (fullD x z y) F - compose 1 F (fullD x z y)
  else compose r (fullD x z y) F + compose 1 F (fullD x z y)

theorem project_period (j : ℤ) : projectL (R := R) (j+2) = projectL j := by
  apply LinearMap.ext; intro v; simp [projectL]

theorem include_period (j : ℤ) : includeL (R := R) (j+2) = includeL j := rfl

theorem compressed_period (r : ℤ) (F : Graded R) (h : ∀ j, F (j+2) = F j) (j : ℤ) :
    compress r F (j+2) = compress r F j := by
  rw [compress, show j+2+r=j+r+2 by omega,project_period,h,include_period]; rfl

theorem embedded_corner (r : ℤ) (M : Blocks R) : IsCorner r (embed r M) := by
  constructor
  · intro j; rw [embed,show j+2+r=j+r+2 by omega,include_period,project_period]
    simp [matAt,embed]
  · funext j; apply LinearMap.ext; intro v
    simp [cut,projector,embed_apply]

@[simp] theorem compress_embed (r : ℤ) (M : Blocks R) (j : ℤ) :
    compress r (embed r M) j = actLinear (matAt M j) := by
  apply LinearMap.ext; intro v
  simp [compress,embed_apply,actLinear]

theorem actLinear_injective : Function.Injective (actLinear (R := R)) := by
  intro A B h
  exact (all_linear_maps (actLinear B)).unique h rfl

theorem embed_injective (r : ℤ) : Function.Injective (embed (R := R) r) := by
  intro M N h
  apply Prod.ext
  · apply actLinear_injective
    simpa [matAt] using congrArg (fun F : Graded R => compress r F 0) h
  · apply actLinear_injective
    simpa [matAt] using congrArg (fun F : Graded R => compress r F 1) h

theorem compress_determines {r : ℤ} {F G : Graded R} (hf : IsCorner r F) (hg : IsCorner r G)
    (h : ∀ j, compress r F j = compress r G j) : F = G := by
  have eq : cut r F = cut r G := by
    funext j; apply LinearMap.ext; intro v
    change includeL (j+r) (compress r F j (projectL j v)) =
      includeL (j+r) (compress r G j (projectL j v))
    rw [h]
  rw [hf.projected,hg.projected] at eq
  exact eq

theorem all_corner_maps {r : ℤ} {F : Graded R} (hf : IsCorner r F) : ∃! M, embed r M = F := by
  obtain ⟨A,ha,_⟩ := all_linear_maps (compress r F 0)
  obtain ⟨B,hb,_⟩ := all_linear_maps (compress r F 1)
  have ht : embed r (A,B) = F := by
    apply compress_determines (embedded_corner _ _) hf
    intro j
    rw [compress_embed, periodic_reduce (compress r F) (compressed_period r F hf.periodic) j]
    rcases show j%2=0 ∨ j%2=1 by omega with h|h
    · simp [matAt,h,ha]
    · simp [matAt,h,hb]
  exact ⟨(A,B),ht,fun _ h => embed_injective r (h.trans ht.symm)⟩

theorem matAt_prod (s j : ℤ) (M N : Blocks R) :
    matAt (prod s M N) j = mulM (matAt M (j+s)) (matAt N j) := by
  by_cases hj : j%2=0 <;> by_cases hs : s%2=0 <;> simp [prod,matAt,sum_parity,hj,hs]

theorem embed_prod (r s : ℤ) (M N : Blocks R) :
    compose s (embed r M) (embed s N) = embed (r+s) (prod s M N) := by
  funext j; apply LinearMap.ext; intro v
  simp only [compose,LinearMap.comp_apply,embed_apply,projection,matAt_prod,act_mul,
    show j+s+r=j+(r+s) by omega]

theorem act_sub (M N : Four R) (v : Pair R) : act (M-N) v = act M v - act N v := by
  simp [act,Prod.ext_iff]; constructor <;> ring

theorem act_add (M N : Four R) (v : Pair R) : act (M+N) v = act M v + act N v := by
  simp [act,Prod.ext_iff]; constructor <;> ring

theorem embed_sub (r : ℤ) (M N : Blocks R) :
    embed r (M-N) = embed r M - embed r N := by
  funext j; apply LinearMap.ext; intro v
  have h : matAt (M-N) j = matAt M j - matAt N j := by
    by_cases hj : j%2=0 <;> simp [matAt,hj]
  simp only [embed_apply,h,act_sub,map_sub,Pi.sub_apply,LinearMap.sub_apply]

theorem embed_add (r : ℤ) (M N : Blocks R) :
    embed r (M+N) = embed r M + embed r N := by
  funext j; apply LinearMap.ext; intro v
  have h : matAt (M+N) j = matAt M j + matAt N j := by
    by_cases hj : j%2=0 <;> simp [matAt,hj]
  simp only [embed_apply,h,act_add,map_add,Pi.add_apply,LinearMap.add_apply]

@[simp] theorem embed_zero (r : ℤ) : embed (R := R) r 0 = 0 := by
  simpa using embed_sub r (0 : Blocks R) 0

theorem D_left (x z y : R) (r : ℤ) (M : Blocks R) :
    compose r (fullD x z y) (embed r M) =
      embed (r+1) (prod r (leftD x z y,rightD x z y) M) := by
  funext j; apply LinearMap.ext; intro v
  simp only [compose,LinearMap.comp_apply,embed_apply,include_chain,matAt_prod,act_mul,
    add_assoc]
  rfl

theorem D_right (x z y : R) (r : ℤ) (M : Blocks R) :
    compose 1 (embed r M) (fullD x z y) =
      embed (r+1) (prod 1 M (leftD x z y,rightD x z y)) := by
  funext j; apply LinearMap.ext; intro v
  simp only [compose,LinearMap.comp_apply,embed_apply,project_chain,matAt_prod,act_mul,
    show j+1+r=j+(r+1) by omega]
  rfl

theorem delta_embed (x z y : R) (r : ℤ) (M : Blocks R) :
    delta x z y r (embed r M) = embed (r+1) (internalD x z y r M) := by
  unfold delta internalD
  by_cases h : r%2=0 <;> simp only [h,if_true,if_false,D_left,D_right,embed_sub,embed_add]

variable {x z y : R}

def cycle (ρ : Residue k x z y) (r : ℤ) (a : k) : Graded R := embed r (rep ρ r a)

theorem cycle_closed (ρ : Residue k x z y) (r : ℤ) (a : k) :
    IsCorner r (cycle ρ r a) ∧ delta x z y r (cycle ρ r a) = 0 :=
  ⟨embedded_corner _ _,by rw [cycle,delta_embed,rep_cycle,embed_zero]⟩

theorem cycle_mul (ρ : Residue k x z y) (r s : ℤ) (a b : k) :
    compose s (cycle ρ r a) (cycle ρ s b) = cycle ρ (r+s) (gradedMul r s a b) := by
  rw [cycle,cycle,cycle,embed_prod,rep_product]

theorem cycle_add (ρ : Residue k x z y) (r : ℤ) (a b : k) :
    cycle ρ r (a+b) = cycle ρ r a + cycle ρ r b := by rw [cycle,rep_add,embed_add]; rfl

theorem cycle_unit (ρ : Residue k x z y) : cycle ρ 0 1 = projector := by
  funext j; apply LinearMap.ext; intro v
  by_cases h : j%2=0 <;> simp [cycle,embed_apply,matAt,rep_form,scalarM,act,projector,h]

theorem corner_classification (hr : Regular x z y) (ρ : Residue k x z y)
    (r : ℤ) (F : Graded R) (hf : IsCorner r F) (hclosed : delta x z y r F = 0) :
    ∃! a : k, ∃ G, IsCorner (r-1) G ∧ F = cycle ρ r a + delta x z y (r-1) G := by
  obtain ⟨M,rfl,_⟩ := all_corner_maps hf
  have hm : internalD x z y r M = 0 := by
    apply embed_injective (r+1); rw [← delta_embed,hclosed,embed_zero]
  obtain ⟨a,⟨N,hN⟩,hu⟩ := unique_rep hr ρ r M hm
  refine ⟨a,⟨embed (r-1) N,embedded_corner _ _,?_⟩,?_⟩
  · rw [delta_embed,sub_add_cancel,cycle,← embed_add,hN]
  · rintro b ⟨G,hg,hG⟩
    obtain ⟨T,rfl,_⟩ := all_corner_maps hg
    rw [delta_embed,sub_add_cancel,cycle,← embed_add] at hG
    exact hu b ⟨T,embed_injective r hG⟩

theorem xz_corner (k : Type u) [Field k] (r : ℤ) (F : Graded (R3 k)) (hf : IsCorner r F)
    (hclosed : delta (X₁ k) (X₂ k) (X₃ k) r F = 0) :
    ∃! a : k, ∃ G, IsCorner (r-1) G ∧
      F = cycle (xyz_residue k) r a + delta (X₁ k) (X₂ k) (X₃ k) (r-1) G :=
  corner_classification (xyz_regular k) (xyz_residue k) r F hf hclosed

#print axioms all_corner_maps
#print axioms embed_prod
#print axioms delta_embed
#print axioms cycle_mul
#print axioms xz_corner
end HigherReconstruction.AbsoluteFixture.XZ
