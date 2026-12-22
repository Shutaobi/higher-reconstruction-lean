import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31

/-! The actual odd basis coordinates of the free reduction. First
take the original P-linear coordinate map through π, then
descend scalar linearity using the same actual fibre action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
variable {n : ℕ} (b : Module.Basis (Fin n) (P k I) (Q.size.part (P k I) (-1)))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalShiftOddPMap31 :
    letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
    Q.size.part (P k I) (-1) →ₗ[P k I] (Fin n → R) := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  refine { toFun := fun x j => s.π (b.repr x j), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    funext j
    change s.π (b.repr (x+y) j) = s.π (b.repr x j)+s.π (b.repr y j)
    rw [map_add,Finsupp.add_apply,map_add]
  · intro r x
    funext j
    change s.π (b.repr (r • x) j) = s.π r*s.π (b.repr x j)
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]

def literalShiftOddPQuotient31 :
    letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
    Factor.literalShiftFree31 Q →ₗ[P k I] (Fin n → R) := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  refine (LinearMap.range (Factor.literalShiftScalar31 Q)).liftQ (literalShiftOddPMap31 s Q b) ?_
  rintro y ⟨x,rfl⟩
  change literalShiftOddPMap31 s Q b (Factor.literalShiftScalar31 Q x) = 0
  funext j
  change s.π (b.repr (F • x) j) = 0
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,s.kill,zero_mul]

include b in
def literalShiftOddCoordinates31 : (s.literalShiftFreeCoh31 Q).M →ₗ[R] (Fin n → R) := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  let l := literalShiftOddPQuotient31 s Q b
  refine
    { toFun := (fun x => l (show Factor.literalShiftFree31 Q from x))
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    exact map_add l (show Factor.literalShiftFree31 Q from x) (show Factor.literalShiftFree31 Q from y)
  · intro r x
    obtain ⟨p,rfl⟩ := s.onto r
    let x' : Factor.literalShiftFree31 Q := x
    change l (s.act (s.π p) x') = s.π p • l x'
    rw [s.act_eq (Factor.literalShiftFree_killed31 Q) p x']
    funext j
    exact congrFun (map_smul l p x') j

theorem literalShiftOddCoordinates_mk31 (x : Q.size.part (P k I) (-1)) :
    literalShiftOddCoordinates31 s Q b ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ x) =
      fun j => s.π (b.repr x j) := rfl

#print axioms literalShiftOddPMap31
#print axioms literalShiftOddPQuotient31
#print axioms literalShiftOddCoordinates_mk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
