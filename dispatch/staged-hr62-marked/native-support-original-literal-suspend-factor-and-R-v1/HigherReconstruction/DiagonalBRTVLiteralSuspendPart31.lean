import HigherReconstruction.DiagonalBRTVLiteralSuspendFactor31

/-! Coordinate-identical access between the literal suspended part
in degree i and the original part in degree i+1. No field-level
basis equivalence or independently chosen projection intervenes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSuspendPartOut31 (i j : ℤ) (e : (i+1)%2=j%2) :
    (literalSuspendFactor31 Q).size.part A i →ₗ[A] Q.size.part A j where
  toFun x := ⟨x.val,by
    intro a ha
    apply x.property a
    change 2*((i+(Q.size.w a+1))/2) ≠ i+(Q.size.w a+1)
    omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def literalSuspendPartIn31 (i j : ℤ) (e : (i+1)%2=j%2) :
    Q.size.part A j →ₗ[A] (literalSuspendFactor31 Q).size.part A i where
  toFun x := ⟨x.val,by
    intro a ha
    change 2*((i+(Q.size.w a+1))/2) ≠ i+(Q.size.w a+1) at ha
    exact x.property a (by omega)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def literalSuspendPart31 (i j : ℤ) (e : (i+1)%2=j%2) :
    (literalSuspendFactor31 Q).size.part A i ≃ₗ[A] Q.size.part A j :=
  LinearEquiv.ofLinear (literalSuspendPartOut31 Q i j e) (literalSuspendPartIn31 Q i j e)
    (by apply LinearMap.ext; intro x; exact Subtype.ext rfl)
    (by apply LinearMap.ext; intro x; exact Subtype.ext rfl)

theorem literalSuspendPart_val31 (i j : ℤ) (e : (i+1)%2=j%2)
    (x : (literalSuspendFactor31 Q).size.part A i) : (literalSuspendPart31 Q i j e x).val=x.val :=
  rfl

theorem literalSuspendPart_symm_val31 (i j : ℤ) (e : (i+1)%2=j%2)
    (x : Q.size.part A j) : ((literalSuspendPart31 Q i j e).symm x).val=x.val := rfl

#print axioms literalSuspendPart31
#print axioms literalSuspendPart_val31
#print axioms literalSuspendPart_symm_val31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
