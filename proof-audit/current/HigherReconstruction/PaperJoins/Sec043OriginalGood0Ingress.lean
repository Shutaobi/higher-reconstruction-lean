import HigherReconstruction.HHCOSHomModel
import HigherReconstruction.HHCOSGoodCohomology

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.HHBarMap HigherReconstruction.HHBarMap.DGSide

universe u
variable {k : Type u} [Field k] (P : Negative k)

private theorem killed {i : ℤ} (hi : i ≠ 0) {x : P.D.T} (hx : x ∈ P.D.W i) :
    P.projCut 0 x = 0 := by
  rcases lt_or_gt_of_ne hi with hl | hg
  · exact P.projCut_below 0 hl hx
  · have e : x = 0 := by simpa only [P.nonpos i hg, Submodule.mem_bot] using hx
    rw [e, map_zero]

private theorem degreeZero : P.truncW 0 0 = ⊤ := by
  apply top_unique
  rw [← P.trunc_spans 0]
  apply iSup_le
  intro i
  by_cases hi : i = 0
  · subst i
    exact le_rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := P.trunc_repr 0 hy
    rw [killed P hi hx]
    exact Submodule.zero_mem _

private theorem cutDiffZero (y : P.Trunc 0) : P.truncD 0 y = 0 := by
  have hy : y ∈ P.truncW 0 0 := by rw [degreeZero P]; trivial
  have hd : P.truncD 0 y ∈ P.truncW 0 ((0:ℤ)+1) := P.trunc_grade 0 hy
  obtain ⟨x,hx,e⟩ := P.trunc_repr 0 hd
  exact e.symm.trans (killed P (by decide : (0:ℤ)+1 ≠ 0) hx)

def canonicalAug : Augmentation P.D (P.good 0).T where
  nonpos := P.nonpos
  π := P.projCut 0
  lower := by
    intro i hi x hx
    exact killed P hi hx
  d x := (P.truncD_mk 0 x).symm.trans (cutDiffZero P _)

def baseLabel : H P.D 0 →ₗ[k] P.Trunc 0 :=
  (At.boundaries P.D.W P.D.d 0).liftQ
    ((P.projCut 0).toLinearMap.comp (At.cycles P.D.W P.D.d 0).subtype) (by
      intro x hx
      change P.projCut 0 x.val = 0
      exact (P.projCut_at 0 x.property.1).mpr hx)

theorem baseLabel_mk (x : At.cycles P.D.W P.D.d 0) :
    baseLabel P ((At.boundaries P.D.W P.D.d 0).mkQ x) = P.projCut 0 x.val := rfl

theorem baseLabel_bijective : Function.Bijective (baseLabel P) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      change P.projCut 0 x.val = 0 → (At.boundaries P.D.W P.D.d 0).mkQ x = 0
      intro h
      rw [At.zero_iff]
      exact (P.projCut_at 0 x.property.1).mp h
  · intro y
    have hy : y ∈ P.truncW 0 0 := by rw [degreeZero P]; trivial
    obtain ⟨x,hx,rfl⟩ := P.trunc_repr 0 hy
    exact ⟨(At.boundaries P.D.W P.D.d 0).mkQ ⟨x,hx,P.zero_cycle hx⟩, rfl⟩

theorem baseLabel_unit :
    baseLabel P ((At.boundaries P.D.W P.D.d 0).mkQ
      ⟨1,P.D.valid.unit,P.zero_cycle P.D.valid.unit⟩) = 1 :=
  map_one (P.projCut 0)

theorem baseLabel_mul (x y : At.cycles P.D.W P.D.d 0) :
    let hxy : x.val * y.val ∈ P.D.W 0 := by
      simpa only [zero_add] using P.D.valid.product x.property.1 y.property.1
    baseLabel P ((At.boundaries P.D.W P.D.d 0).mkQ
      ⟨x.val*y.val,hxy,P.zero_cycle hxy⟩) =
      baseLabel P ((At.boundaries P.D.W P.D.d 0).mkQ x) *
      baseLabel P ((At.boundaries P.D.W P.D.d 0).mkQ y) :=
  map_mul (P.projCut 0) x.val y.val

def canonicalTagged [Nontrivial P.D.T] :
    Tagged (X:=P.D) ((HomBasis.choose P.D).presentation (canonicalAug P)) (baseLabel P) :=
  (HomBasis.choose P.D).tag (canonicalAug P) (baseLabel P) (fun _ => rfl)

variable {R : Type u} [Ring R] [Algebra k R]

def markedAug (e : P.Trunc 0 ≃ₐ[k] R) : Augmentation P.D R where
  nonpos := P.nonpos
  π := e.toAlgHom.comp (P.projCut 0)
  lower := by
    intro i hi x hx
    change e (P.projCut 0 x) = 0
    rw [killed P hi hx, map_zero]
  d x := by
    change e (P.projCut 0 (P.D.d x)) = 0
    have hd : P.projCut 0 (P.D.d x) = 0 := (canonicalAug P).d x
    rw [hd, map_zero]

def markedTagged [Nontrivial P.D.T] (e : P.Trunc 0 ≃ₐ[k] R) :
    Tagged (X:=P.D) ((HomBasis.choose P.D).presentation (markedAug P e))
      (fun z => e (baseLabel P z)) :=
  (HomBasis.choose P.D).tag (markedAug P e) (fun z => e (baseLabel P z)) (fun _ => rfl)

#print axioms canonicalAug
#print axioms baseLabel_bijective
#print axioms baseLabel_mul
#print axioms canonicalTagged
#print axioms markedTagged
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
