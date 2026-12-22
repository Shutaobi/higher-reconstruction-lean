import HigherReconstruction.D5GeoCornerCenter

/-!
Transport a central corner to a spanning field-valued representation,
and descend a centre calculation to the actual generic fibre over
K((t)).  We only use faithfulness along the regular row.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
open ResidueDual ResidueDual.Series Odd
open scoped TensorProduct
universe u
variable {K F R : Type u} [Field K] [Field F] [Algebra (O K) F]
    [Ring R] [Algebra (O K) R]

open Odd.Cube
variable {e : R}

omit [Algebra (O K) F] in
theorem central_image {G : Type u} [Ring G] [Algebra F G] [Algebra (O K) G]
    (ι : R →ₐ[O K] G) (full : ⊤ ≤ Submodule.span F (Set.range ι))
    (idem : e*e=e) {a : R} (h : CentralCorner e a) : CentralCorner (ι e) (ι a) := by
  refine ⟨⟨by rw [← map_mul,h.1.1],by rw [← map_mul,h.1.2]⟩,?_⟩
  have test (v : G) (hv : v ∈ Submodule.span F (Set.range ι)) :
      ι a*(ι e*v*ι e)=(ι e*v*ι e)*ι a := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x,rfl⟩ := hx
      have hs : Supported e (e*x*e) :=
        ⟨by rw [← mul_assoc,← mul_assoc,idem],by rw [mul_assoc _ e e,idem]⟩
      rw [← map_mul,← map_mul,← map_mul,← map_mul,h.2 _ hs]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add,add_mul,mul_add,add_mul,hx,hy]
    | smul c x _ hx => rw [mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,hx]
  intro v hv
  simpa only [hv.1,hv.2] using test v (full Submodule.mem_top)

variable [Algebra K R] [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)]
    (s : Separated K R) (row : Odd.Row K e)

include s row

theorem pull_central {a : R} (sup : Supported e a)
    (c : CentralCorner (lattice (k:=K) e) (lattice (k:=K) a)) : CentralCorner e a := by
  refine ⟨sup,?_⟩
  intro x hx
  apply sub_eq_zero.mp
  apply row.faith s
  · rw [mul_sub,← mul_assoc,sup.1,← mul_assoc,hx.1]
  · have l (p q : R) : lattice (k:=K) p*lattice (k:=K) q=lattice (k:=K) (p*q) := by
      rw [← part_lattice,← part_lattice,← part_lattice,part_mul,Nat.add_zero]
    rw [map_sub,← l,← l,sub_eq_zero]
    apply c.2
    exact ⟨by rw [l,hx.1],by rw [l,hx.2]⟩

theorem scalar_corner (scalar : ∀ a, CentralCorner e a → ∃ r : O K, a=r • e) :
    GenericallyScalar K e := by
  intro d h
  obtain ⟨n,a,rfl⟩ := part_rep d
  let b := e*a*e
  have sup : Supported e b :=
    ⟨by unfold b; rw [← mul_assoc,← mul_assoc,row.idem],
      by unfold b; rw [mul_assoc _ e e,row.idem]⟩
  have eq : part (K:=K) n b=part (K:=K) n a := by
    have g := congrArg (fun x => x*lattice (k:=K) e) h.1.1
    dsimp only at g
    rw [h.1.2,← part_lattice,part_mul,part_mul,Nat.zero_add,Nat.add_zero] at g
    exact g
  let t := (PowerSeries.X:O K)^(3*n)
  have ec : lattice (k:=K) b=t • part (K:=K) n a := by
    rw [← eq,← map_smul,← part_lattice]
    simpa only [Nat.zero_add] using (part_shift (K:=K) 0 n b).symm
  have h' : CentralCorner (lattice (k:=K) e) (lattice (k:=K) b) := by
    rw [ec]
    exact ⟨⟨by rw [mul_smul_comm,h.1.1],by rw [smul_mul_assoc,h.1.2]⟩,
      fun v hv => by rw [smul_mul_assoc,mul_smul_comm,h.2 v hv]⟩
  obtain ⟨r,hr⟩ := scalar b (pull_central s row sup h')
  exact ⟨frac r (3*n),by rw [part_tmul,← hr,eq]⟩

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
