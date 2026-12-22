import HigherReconstruction.DiagonalConeTriangle

/-!
In the actual signed mapping cone of a quasi-isomorphism, a closed
element in any integer degree is an actual boundary in the same cone.
No change of cone convention or of underlying complexes is used.
-/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower
universe u v
variable {k : Type u} [CommRing k] {D E : Cochain.{u,v} k}

theorem mappingCone_boundary_of_quasi31 (f : Chain D E) (hf : Quasi f)
    (n : ℤ) (x : (mappingCone f).X (n+1)) (hx : (mappingCone f).d (n+1) x = 0) :
    ∃ y : (mappingCone f).X n, (mappingCone f).d n y = x := by
  have h₁ : E.d (n+1) x.1 + f.app (n+1+1) x.2 = 0 :=
    congrArg (fun z : (mappingCone f).X (n+1+1) => z.1) hx
  have hn : -D.d (n+1+1) x.2 = 0 :=
    congrArg (fun z : (mappingCone f).X (n+1+1) => z.2) hx
  have h₂ : D.d (n+1+1) x.2 = 0 := neg_eq_zero.mp hn
  have hF : E.d (n+1) (-x.1) = f.app (n+1+1) x.2 := by
    calc
      _ = -(E.d (n+1) x.1) := map_neg _ _
      _ = -(E.d (n+1) x.1 + f.app (n+1+1) x.2) + f.app (n+1+1) x.2 := by abel
      _ = _ := by rw [h₁, neg_zero, zero_add]
  obtain ⟨u,hu⟩ := hf.detect (n+1) x.2 h₂ ⟨-x.1,hF⟩
  have hC : E.d (n+1) (x.1 + f.app (n+1) u) = 0 := by
    rw [map_add, f.comm, hu]
    exact h₁
  obtain ⟨v,hv,w,hw⟩ := hf.lift n (x.1 + f.app (n+1) u) hC
  refine ⟨(w,v-u),?_⟩
  apply Prod.ext
  · change E.d n w + f.app (n+1) (v-u) = x.1
    rw [map_sub]
    calc
      _ = (f.app (n+1) v + E.d n w) - f.app (n+1) u := by abel
      _ = _ := by rw [hw, add_sub_cancel_right]
  · change -D.d (n+1) (v-u) = x.2
    rw [map_sub,hv,hu,zero_sub,neg_neg]

#print axioms mappingCone_boundary_of_quasi31
end HigherReconstruction.DiagonalTriangle
end
