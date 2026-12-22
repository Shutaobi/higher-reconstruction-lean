import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightExtraCancel21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightNilSeam21

/-! The actual right horizontal sector on the old empty B cell.
There is no old B pair or P_F/B seam. The new outer and new seam
are read in their two original output cells; their sum is exactly
the identity minus the right unit section followed by augmentation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorRightNilSector_defect21 {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j m r : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (keep : NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r →ₗ[k] V)
    (read : NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b,vA,m+r,.nil b⟩ : NativeGraphKellerIndex21 b a₁) j 0 →ₗ[k] V)
    (x : NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r) :
    let I : NativeGraphKellerIndex21 b₁ a₁ := ⟨c,b₁,vA,m,.nil b₁⟩
    let I' := nativeKellerMixedAppendLastB21 I b r
    let J : NativeGraphKellerIndex21 b a₁ := ⟨c,b,vA,m+r,.nil b⟩
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
    let out := nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b j (add_zero r)
    let d : NativeKellerMixedBarExteriorCell21 F a b I' j 0 →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J j 0 :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₁) vA (.nil b) j m r 0
    let aug := nativeKellerMixedBarExteriorRightNilAug21 F a b vA j (rfl : m+r=m+r)
    let ins := nativeKellerMixedBarExteriorRightNilSection21 F a b vA j (m+r)
    keep (out (s x)) + read (d (s x)) = keep x - read (ins (aug x)) := by
  intro I I' J s out d aug ins
  have hOut : out (s x)=x :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorRightOuter_extra21 F a b I j r) x
  have hSeam : d (s x)=-(ins (aug x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorRightNilSeam_extra21 F a b (b₁:=b₁) vA j m r) x
  calc
    _ = keep x+read (-(ins (aug x))) := congrArg₂ (· + ·) (congrArg keep hOut) (congrArg read hSeam)
    _ = keep x+ -(read (ins (aug x))) := congrArg (fun t => keep x+t) (map_neg read (ins (aug x)))
    _ = _ := (sub_eq_add_neg _ _).symm

#print axioms nativeKellerMixedBarExteriorRightNilSector_defect21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
