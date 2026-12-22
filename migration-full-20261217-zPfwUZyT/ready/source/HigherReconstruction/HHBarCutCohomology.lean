import HigherReconstruction.HHBarCutEdge

/-!
# §4: good truncation on actual homogeneous cohomology quotients

This comparison does not rely on a minimal model. It is induced by the
dg quotient and is valid in every retained degree, including the bottom.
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


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)


namespace At

def cycles (w : ℤ → Submodule k X) (d : X →ₗ[k] X) (i : ℤ) :=
  w i ⊓ LinearMap.ker d

def boundaries (w : ℤ → Submodule k X) (d : X →ₗ[k] X) (i : ℤ) :
    Submodule k (cycles w d i) :=
  ((w (i-1)).map d).comap (cycles w d i).subtype

abbrev H (w : ℤ → Submodule k X) (d : X →ₗ[k] X) (i : ℤ) :=
  cycles w d i ⧸ boundaries w d i

theorem zero_iff {w : ℤ → Submodule k X} {d : X →ₗ[k] X} {i : ℤ} (x : cycles w d i) :
    (boundaries w d i).mkQ x = 0 ↔ ∃ y ∈ w (i-1), d y = x.val := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

end At

noncomputable def cyclesProjection (i : ℤ) :
    At.cycles P.weight P.dQ i →ₗ[k] At.cycles (P.truncW c) (P.truncD c) i :=
  (P.projCut c).toLinearMap.restrict (by
    intro x hx
    have z : P.dQ x = 0 := hx.2
    refine ⟨P.trunc_mem c hx.1,?_⟩
    change P.truncD c (P.projCut c x) = 0
    rw [P.truncD_mk,z,map_zero])

noncomputable def cohomologyProjection (i : ℤ) :
    At.H P.weight P.dQ i →ₗ[k] At.H (P.truncW c) (P.truncD c) i :=
  (At.boundaries P.weight P.dQ i).mapQ _ (P.cyclesProjection c i) (by
    rintro x ⟨y,hy,e⟩
    exact ⟨P.projCut c y,P.trunc_mem c hy,congrArg (P.projCut c) e⟩)

theorem cohomologyProjection_mk (i : ℤ) (x : At.cycles P.weight P.dQ i) :
    P.cohomologyProjection c i ((At.boundaries P.weight P.dQ i).mkQ x) =
      (At.boundaries (P.truncW c) (P.truncD c) i).mkQ (P.cyclesProjection c i x) := rfl

theorem reflects_d {i : ℤ} (hi : c ≤ i) {x : Q} (hx : x ∈ P.weight i)
    (e : P.truncD c (P.projCut c x) = 0) : P.dQ x = 0 :=
  (P.projCut_above c (by omega : c < i+1) (P.dQ_grade hx)).mp e

theorem reflects_boundaries {i : ℤ} (hi : c ≤ i) {x : Q} (hx : x ∈ P.weight i)
    {y : P.Trunc c} (hy : y ∈ P.truncW c (i-1)) (e : P.truncD c y = P.projCut c x) :
    ∃ z ∈ P.weight (i-1), P.dQ z = x := by
  obtain ⟨v,hv,rfl⟩ := P.trunc_repr c hy
  have z : P.projCut c (x - P.dQ v) = 0 := by
    rw [map_sub,← P.truncD_mk,e,sub_self]
  have hd := P.dQ_grade hv
  rw [Int.sub_add_cancel] at hd
  have h := Submodule.sub_mem _ hx hd
  rcases lt_or_eq_of_le hi with gt|rfl
  · exact ⟨v,hv,(sub_eq_zero.mp ((P.projCut_above c gt h).mp z)).symm⟩
  · obtain ⟨u,hu,eu⟩ := (P.projCut_at _ h).mp z
    exact ⟨u+v,Submodule.add_mem _ hu hv,by rw [map_add,eu,sub_add_cancel]⟩

theorem cohomology_bijective (i : ℤ) (hi : c ≤ i) :
    Function.Bijective (P.cohomologyProjection c i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      change P.cohomologyProjection c i ((At.boundaries P.weight P.dQ i).mkQ x) = 0 →
        (At.boundaries P.weight P.dQ i).mkQ x = 0
      rw [cohomologyProjection_mk,At.zero_iff,At.zero_iff]
      rintro ⟨y,hy,e⟩
      exact P.reflects_boundaries c hi x.property.1 hy e
  · intro b
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      obtain ⟨x,hx,e⟩ := P.trunc_repr c y.property.1
      have h : P.truncD c (P.projCut c x) = 0 := e.symm ▸ (show P.truncD c y.val = 0 from y.property.2)
      let u : At.cycles P.weight P.dQ i := ⟨x,hx,P.reflects_d c hi hx h⟩
      refine ⟨(At.boundaries P.weight P.dQ i).mkQ u,?_⟩
      rw [cohomologyProjection_mk]
      exact congrArg (At.boundaries (P.truncW c) (P.truncD c) i).mkQ (Subtype.ext e :
        P.cyclesProjection c i u = y)

noncomputable def cohomologyCut (i : ℤ) (hi : c ≤ i) :
    At.H P.weight P.dQ i ≃ₗ[k] At.H (P.truncW c) (P.truncD c) i :=
  LinearEquiv.ofBijective _ (P.cohomology_bijective c i hi)

theorem cohomology_below (i : ℤ) (hi : i < c) :
    Subsingleton (At.H (P.truncW c) (P.truncD c) i) := by
  have h (a : At.H (P.truncW c) (P.truncD c) i) : a = 0 := by
    induction a using Submodule.Quotient.induction_on with
    | _ y =>
      have z : y.val ∈ P.truncW c i := y.property.1
      rw [P.trunc_below c hi,Submodule.mem_bot] at z
      rw [show y = 0 from Subtype.ext z]
      rfl
  exact ⟨fun x y => (h x).trans (h y).symm⟩

#print axioms cohomologyCut
#print axioms cohomology_below
end HigherReconstruction.HHBarMap.DGSide

