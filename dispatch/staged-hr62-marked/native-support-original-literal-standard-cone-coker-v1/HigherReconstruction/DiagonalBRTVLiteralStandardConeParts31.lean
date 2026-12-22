import HigherReconstruction.DiagonalBRTVLiteralStandardBlockCone31

/-! The actual parity spaces of the literal cone are the specified
original target parity and the shifted original source parity.
The maps are the literal coordinate restrictions and joins. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)

def literalConePartsSplit31 (i j : ℤ) (hij : (i+1)%2=j%2) :
    (literalConeShape31 Q T).part A i →ₗ[A] T.size.part A i × Q.size.part A j where
  toFun x := (⟨fun a => x.val (Sum.inl a),fun a ha => x.property (Sum.inl a) ha⟩,
    ⟨fun a => x.val (Sum.inr a),fun a ha => x.property (Sum.inr a) (by
      change 2*((i+(Q.size.w a+1))/2)≠i+(Q.size.w a+1)
      omega)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def literalConePartsJoin31 (i j : ℤ) (hij : (i+1)%2=j%2) :
    (T.size.part A i × Q.size.part A j) →ₗ[A] (literalConeShape31 Q T).part A i where
  toFun x := ⟨Sum.elim x.1.val x.2.val,by
    rintro (a|a) ha
    · exact x.1.property a ha
    · exact x.2.property a (by
        change 2*((i+(Q.size.w a+1))/2)≠i+(Q.size.w a+1) at ha
        omega)⟩
  map_add' x y := Subtype.ext (funext (fun z => by cases z <;> rfl))
  map_smul' r x := Subtype.ext (funext (fun z => by cases z <;> rfl))

def literalConePartsEquiv31 (i j : ℤ) (hij : (i+1)%2=j%2) :
    (literalConeShape31 Q T).part A i ≃ₗ[A] T.size.part A i × Q.size.part A j :=
  LinearEquiv.ofLinear (literalConePartsSplit31 Q T i j hij) (literalConePartsJoin31 Q T i j hij)
    (by ext x <;> rfl)
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext a
      cases a <;> rfl)

theorem literalConeParts_left31 (i j : ℤ) (hij : (i+1)%2=j%2)
    (x : (literalConeShape31 Q T).part A i) (a : T.size.idx) :
    (literalConePartsEquiv31 Q T i j hij x).1.val a=x.val (Sum.inl a) := rfl

theorem literalConeParts_right31 (i j : ℤ) (hij : (i+1)%2=j%2)
    (x : (literalConeShape31 Q T).part A i) (a : Q.size.idx) :
    (literalConePartsEquiv31 Q T i j hij x).2.val a=x.val (Sum.inr a) := rfl

#print axioms literalConePartsEquiv31
#print axioms literalConeParts_left31
#print axioms literalConeParts_right31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
