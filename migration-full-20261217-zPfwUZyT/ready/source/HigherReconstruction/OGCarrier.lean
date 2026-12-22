import HigherReconstruction.PDMultiplicative

/-!
# Direct-sum carriers inside ambient products of all cohomological degrees

Only a finite sum of homogeneous terms belongs to the underlying
ordinary algebra. Completion within each homogeneous piece is kept.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Ordinary
variable {G : Grading k V} {H : Grading k W}

variable (G)

def span : Submodule k V := ⨆ i, G.C i

theorem contains (i : ℤ) : G.C i ≤ span G := le_iSup G.C i

def part (i : ℤ) := (G.C i).comap (span G).subtype

theorem part_top : (⨆ i, part G i) = ⊤ := by
  apply Submodule.map_injective_of_injective (f:=(span G).subtype) (span G).subtype_injective
  rw [Submodule.map_iSup,Submodule.map_top,Submodule.range_subtype]
  apply congrArg iSup
  funext i
  rw [part,Submodule.map_comap_subtype,inf_of_le_right (contains G i)]

theorem ind_of_separation
    (h : ∀ n, ∃ p : Module.End k V, (∀ x ∈ G.C n, p x = x) ∧
      ∀ m, m≠n → ∀ x ∈ G.C m, p x = 0) :
    DirectSum.IsInternal (part G) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top _ (part_top G)
  intro i
  obtain ⟨p,hp,hp'⟩ := h i
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  have hk : (⨆ j, ⨆ _ : j ≠ i, part G j) ≤ LinearMap.ker (p.comp (span G).subtype) := by
    apply iSup_le;intro j
    apply iSup_le;intro he
    intro y hy
    exact hp' j he y.val hy
  apply Subtype.ext
  exact (hp _ hx).symm.trans (hk hy)

theorem d_mem {x : V} (hx : x ∈ span G) : G.d x ∈ span G := by
  have h : span G ≤ (span G).comap G.d :=
    iSup_le fun i _ hy => contains G (i+1) (G.shift hy)
  exact h hx

def finite : Grading k (span G) where
  C := part G
  d := (G.d.comp (span G).subtype).codRestrict _ (fun x => d_mem G x.property)
  sq := by intro x;exact Subtype.ext (G.sq x.val)
  shift := by intro n x hx;exact G.shift (show x.val ∈ G.C n from hx)

def inclusion : Chain (finite G) G where
  f := (span G).subtype
  graded := by intro i x hx;exact hx
  comm _ := rfl

theorem inclusion_quasi : QuasiIso (inclusion G) := by
  apply ConeExact.quasiIso;intro n a b _ hb _ he
  refine ⟨⟨b,contains G n hb⟩,0,hb,(G.C _).zero_mem,?_,?_⟩
  · exact Subtype.ext he.symm
  · change b = b + G.d 0
    rw [map_zero,add_zero]

variable {G} (F : Chain G H)

theorem map_mem {x : V} (hx : x ∈ span G) : F.f x ∈ span H := by
  have h : span G ≤ (span H).comap F.f :=
    iSup_le fun i _ hy => contains H i (F.graded hy)
  exact h hx

def restrict : Chain (finite G) (finite H) where
  f := (F.f.comp (span G).subtype).codRestrict _ (fun x => map_mem F x.property)
  graded := by intro n x hx;exact F.graded (show x.val ∈ G.C n from hx)
  comm x := Subtype.ext (F.comm x.val)

theorem restrict_quasi (h : QuasiIso F) : QuasiIso (restrict F) := by
  apply ConeExact.quasiIso
  intro n a b ha hb hda hdb
  obtain ⟨u,v,hu,hv,he,hg⟩ := h.cone n a.val b.val ha hb
    (congrArg Subtype.val hda) (congrArg Subtype.val hdb)
  exact ⟨⟨u,contains G n hu⟩,⟨v,contains H (n-1) hv⟩,hu,hv,Subtype.ext he,Subtype.ext hg⟩

#print axioms ind_of_separation
#print axioms inclusion_quasi
#print axioms restrict_quasi
end Ordinary
end HigherReconstruction.PCDual
