import HigherReconstruction.HHBarGradedTotal

/-!
# §4: a graded dg quasi-isomorphism induces a total unary quasi-isomorphism

This connects the per-degree quotient cohomology used with strict dg
arrows to the total direct-sum unary cohomology used in the Taylor
model. No choice of a splitting of cycles or homotopy inverse is made.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


namespace StrictDG
variable {V : ℤ → Submodule k Q} {d : Q →ₗ[k] Q} {V' : ℤ → Submodule k Q'}
  {d' : Q' →ₗ[k] Q'} {V'' : ℤ → Submodule k Q''} {d'' : Q'' →ₗ[k] Q''}
  (F : StrictDG V d V' d') (G : StrictDG V' d' V'' d'')


theorem linear_chain : d'.comp F.alg.toLinearMap = F.alg.toLinearMap.comp d :=
  LinearMap.ext fun x => (F.chain x).symm

theorem reflect_at (hf : F.QuasiIso) {i : ℤ} {x : Q} (hx : x ∈ V i) (cy : d x = 0)
    {y : Q'} (hy : y ∈ V' (i-1)) (e : F.alg x = d' y) :
    ∃ a ∈ V (i-1), d a = x := by
  let z : At.cycles V d i := ⟨x,hx,cy⟩
  apply (At.zero_iff z).mp
  apply (hf i).injective
  rw [F.onH_mk,map_zero,At.zero_iff]
  exact ⟨y,hy,e.symm⟩

theorem lift_at (hf : F.QuasiIso) {i : ℤ} {y : Q'} (hy : y ∈ V' i) (cy : d' y = 0) :
    ∃ x ∈ V i, d x = 0 ∧ ∃ z ∈ V' (i-1), F.alg x + d' z = y := by
  let v : At.cycles V' d' i := ⟨y,hy,cy⟩
  obtain ⟨a,ha⟩ := (hf i).surjective ((At.boundaries V' d' i).mkQ v)
  obtain ⟨u,rfl⟩ := (At.boundaries V d i).mkQ_surjective a
  have eq : (At.boundaries V' d' i).mkQ (v - F.cycles i u) = 0 := by
    rw [map_sub,← F.onH_mk,ha,sub_self]
  obtain ⟨z,hz,e⟩ := (At.zero_iff _).mp eq
  change d' z = y - F.alg u.val at e
  exact ⟨u.val,u.property.1,u.property.2,z,hz,by rw [e]; abel⟩

section
variable [DirectSum.Decomposition V] [DirectSum.Decomposition V']
  (gd : ∀ j, ∀ x ∈ V j, d x ∈ V (j+1)) (gd' : ∀ j, ∀ x ∈ V' j, d' x ∈ V' (j+1))


theorem part_alg (i : ℤ) (x : Q) :
    F.alg (At.part V i x) = At.part V' i (F.alg x) := by
  simpa only [add_zero,AlgHom.toLinearMap_apply] using
    At.part_map V V' F.alg.toLinearMap 0
      (fun j _ hx => by rw [add_zero]; exact F.grade hx) i x

include gd gd' in
theorem total_of_quasi (hf : F.QuasiIso) :
    Function.Bijective (Unary.onH F.linear_chain) := by
  apply (Unary.bijective_iff _).mpr
  constructor
  · intro x hx y hy
    suffices x ∈ LinearMap.range d by
      obtain ⟨a,e⟩ := this
      exact ⟨a,e.symm⟩
    apply At.of_parts V
    intro i
    have e : F.alg (At.part V i x) = d' (At.part V' (i-1) y) := by
      rw [part_alg,At.part_d V' d' gd',show F.alg x = d' y from hy]
    obtain ⟨a,_,ha⟩ := F.reflect_at hf (At.part_mem V i x) (At.part_closed V d gd i x hx)
      (At.part_mem V' (i-1) y) e
    exact ⟨a,ha⟩
  · intro y hy
    suffices y ∈ (LinearMap.ker d).map F.alg.toLinearMap ⊔ LinearMap.range d' by
      obtain ⟨_,⟨x,hx,rfl⟩,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp this
      exact ⟨x,hx,z,e⟩
    apply At.of_parts V'
    intro i
    obtain ⟨x,_,hx,z,_,e⟩ := F.lift_at hf (At.part_mem V' i y)
      (At.part_closed V' d' gd' i y hy)
    exact Submodule.mem_sup.mpr ⟨F.alg x,⟨x,hx,rfl⟩,d' z,⟨z,rfl⟩,e⟩

end

theorem total_full (J : StrictDG P.weight P.dQ P'.weight P'.dQ) (hf : J.QuasiIso) :
    Function.Bijective (Unary.onH J.linear_chain) := by
  letI := P.internal.chooseDecomposition
  letI := P'.internal.chooseDecomposition
  exact J.total_of_quasi (fun _ _ h => P.dQ_grade h) (fun _ _ h => P'.dQ_grade h) hf

theorem total_stage (J : StrictDG (P.truncW c) (P.truncD c) (P'.truncW b) (P'.truncD b))
    (hf : J.QuasiIso) : Function.Bijective (Unary.onH J.linear_chain) := by
  letI := (P.trunc_internal c).chooseDecomposition
  letI := (P'.trunc_internal b).chooseDecomposition
  exact J.total_of_quasi (fun _ _ h => P.trunc_grade c h) (fun _ _ h => P'.trunc_grade b h) hf

#print axioms total_of_quasi
#print axioms total_full
#print axioms total_stage
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


