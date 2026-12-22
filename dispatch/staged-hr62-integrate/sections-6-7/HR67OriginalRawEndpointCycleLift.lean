import HigherReconstruction.UBFinal

/-! For one backward Raw edge, use the actual good-truncation lift
of an endpoint zero cycle. Both readbacks are equalities of cycles,
not merely comparisons after passing to H⁰. -/
noncomputable section
namespace HigherReconstruction.PCDual.Unbounded.Raw
open CompletedFiltration PCTensor Ordinary
universe u
variable {k : Type u} [Field k]

abbrev OriginalEndpointZeroCycle (S : PC k) := (whole S.space.data.pc).Z 0

def originalRawEndpointCycleLift (S : PC k) (x : OriginalEndpointZeroCycle S) :
    OriginalEndpointZeroCycle (forget S).negative := by
  let A := (forget S).space
  have h : x.val ∈ A.pc.C 0 := x.property.1
  have g : A.pc.d x.val = 0 := (Submodule.mem_bot k).mp x.property.2.2
  let v : Dual k A.quotient := A.cycleLift x.val h g
  have hv : v ∈ A.tau.pc.C 0 := A.cycle_grade x.val h g
  have hz : A.tau.pc.d v = 0 :=
    A.tau.pc_nonpos (by decide : (0 : ℤ) < 0 + 1) (A.tau.pc.shift hv)
  exact ⟨v,hv,Submodule.mem_top,(Submodule.mem_bot k).mpr hz⟩

theorem originalRawEndpointCycleLift_read (S : PC k) (x : OriginalEndpointZeroCycle S) :
    (wholeMap (endmap S).hom.f).cycles 0 (originalRawEndpointCycleLift S x) = x := by
  apply Subtype.ext
  change (forget S).space.incl.f (originalRawEndpointCycleLift S x).val = x.val
  have h : x.val ∈ (forget S).space.pc.C 0 := x.property.1
  have g : (forget S).space.pc.d x.val = 0 := (Submodule.mem_bot k).mp x.property.2.2
  exact (forget S).space.cycle_incl x.val h g

variable {S T : PC k} (f : (forget S).data.Hom (forget T).data)

theorem originalRawBackwardCycleLift_read (x : OriginalEndpointZeroCycle T) :
    (wholeMap (endmap S).hom.f).cycles 0
        ((wholeMap f.change.hom.f).cycles 0 (originalRawEndpointCycleLift T x)) =
      (wholeMap f.f).cycles 0 x := by
  let z := originalRawEndpointCycleLift T x
  have hx : (forget T).space.incl.f z.val = x.val :=
    congrArg (fun v : OriginalEndpointZeroCycle T => v.val)
      (originalRawEndpointCycleLift_read T x)
  apply Subtype.ext
  exact (f.square z.val).trans (congrArg f.f.f hx)

#print axioms originalRawEndpointCycleLift_read
#print axioms originalRawBackwardCycleLift_read
end HigherReconstruction.PCDual.Unbounded.Raw
end
