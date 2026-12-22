import HigherReconstruction.PeifferNodeEval
import HigherReconstruction.PeifferNodeLine

/-! # Actual polynomial-to-formal scalar and module maps -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
  (r : Reflection k S) (s : r.base)

theorem val_fixed (x : cone k) : atLine r s 0 x.val ∈ r.base := by
  have h := at_sign r s (j:=0) (x:=x.val) ((cone_section k _).mp x.property)
  rw [pow_zero,one_mul] at h
  exact h

def baseEval : cone k →ₐ[k] r.base where
  toFun x := ⟨atLine r s 0 x.val,val_fixed r s x⟩
  map_zero' := Subtype.ext (map_zero (atLine r s 0))
  map_one' := by
    apply Subtype.ext
    change atLine r s 0 (Finsupp.single (0,0,0) 1) = 1
    rw [at_single]
    simp
  map_add' x y := Subtype.ext (map_add (atLine r s 0) x.val y.val)
  map_mul' x y := Subtype.ext (at_mul r s (j:=0)
    ((cone_section k _).mp x.property) ((cone_section k _).mp y.property))
  commutes' c := by
    apply Subtype.ext
    change atLine r s 0 (Finsupp.single (0,0,0) c) = algebraMap k S c
    rw [at_single]
    simp [Algebra.smul_def]

theorem evalU : baseEval r s (cU k) = r.u := by
  apply Subtype.ext
  change atLine r s 0 (Finsupp.single (0,1,0) 1) = r.a*r.a
  rw [at_single]
  simp [pow_two]

theorem evalV : baseEval r s (cV k) = r.v := by
  apply Subtype.ext
  change atLine r s 0 (Finsupp.single (0,1,2) 1) = r.b*r.b
  rw [at_single]
  simp [pow_two]

theorem evalW : baseEval r s (cW k) = r.w := by
  apply Subtype.ext
  change atLine r s 0 (Finsupp.single (0,1,1) 1) = r.a*r.b
  rw [at_single]
  simp

theorem val_odd (x : line k) : atLine r s 1 x.val ∈ r.anti := by
  have h := at_sign r s (j:=1) (x:=x.val) x.property
  rw [pow_one,neg_one_mul] at h
  exact h

def lineEval : line k →ₛₗ[(baseEval r s).toRingHom] r.anti where
  toFun x := ⟨atLine r s 1 x.val,val_odd r s x⟩
  map_add' x y := Subtype.ext (map_add (atLine r s 1) x.val y.val)
  map_smul' a x := Subtype.ext (at_mul r s (j:=1)
    ((cone_section k _).mp a.property) x.property)

theorem evalA : lineEval r s (lineA k) = r.A := by
  apply Subtype.ext
  change atLine r s 1 (Finsupp.single (0,0,0) 1) = r.a
  rw [at_single]
  simp

theorem evalB : lineEval r s (lineB k) = r.B := by
  apply Subtype.ext
  change atLine r s 1 (Finsupp.single (0,0,1) 1) = r.b
  rw [at_single]
  simp

#print axioms baseEval
#print axioms lineEval
end HigherReconstruction.ResidueDual.Node.Cech

