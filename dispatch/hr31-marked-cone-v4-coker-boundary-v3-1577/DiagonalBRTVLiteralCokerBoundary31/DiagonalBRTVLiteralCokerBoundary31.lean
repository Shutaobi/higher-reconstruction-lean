import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! A literal dg boundary induces an ordinary cokernel map through
the odd parity module modulo the original equation. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable (φ : k →+* B) {Q T : Label f}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def literalBoundaryCycle31 (h : ((literal φ f).dg.hom Q T).X (-1)) :
    (literal φ f).dg.ZMap Q T 0 :=
  ⟨show ((literal φ f).dg.hom Q T).X 0 from ((literal φ f).dg.hom Q T).d (-1) h,
    ((literal φ f).dg.hom Q T).dd (-1) h⟩

theorem literalBoundary_raw31 (h : ((literal φ f).dg.hom Q T).X (-1)) :
    raw φ (literalBoundaryCycle31 φ h).val = T.down.D * raw φ (q:=Q) (r:=T) h + raw φ (q:=Q) (r:=T) h * Q.down.D := by
  change raw φ (n:=(-1)+1) (((literal φ f).dg.hom Q T).d (-1) h) = _
  rw [entry_d]
  change T.down.D * raw φ h - -(raw φ h * Q.down.D) = _
  rw [sub_neg_eq_add]

abbrev literalBoundaryEvenBlock31 (h : ((literal φ f).dg.hom Q T).X (-1)) :
    Q.down.size.part B 0 →ₗ[B] T.down.size.part B (-1) :=
  literalBlock31 φ (n:=(-1 : ℤ)) h 0 (-1) (by decide)

abbrev literalBoundaryOddBlock31 (h : ((literal φ f).dg.hom Q T).X (-1)) :
    Q.down.size.part B (-1) →ₗ[B] T.down.size.part B 0 :=
  literalBlock31 φ (n:=(-1 : ℤ)) h (-1) 0 (by decide)

theorem literalBoundary_even31 (h : ((literal φ f).dg.hom Q T).X (-1))
    (y : Q.down.size.part B 0) :
    literalZeroBlock31 φ (literalBoundaryCycle31 φ h).val 0 y =
      T.down.d₁ (literalBoundaryEvenBlock31 φ h y) +
        literalBoundaryOddBlock31 φ h (Q.down.d₀ y) := by
  apply Subtype.ext
  change (raw φ (literalBoundaryCycle31 φ h).val).mulVec y.val =
    T.down.D.mulVec ((raw φ h).mulVec y.val) + (raw φ h).mulVec (Q.down.D.mulVec y.val)
  rw [literalBoundary_raw31,Matrix.add_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

def oddEquationRange31 (Q : Label f) : Submodule B (Q.down.size.part B (-1)) :=
  LinearMap.range (f • (LinearMap.id : Q.down.size.part B (-1) →ₗ[B] Q.down.size.part B (-1)))

abbrev oddFibre31 (Q : Label f) := Q.down.size.part B (-1) ⧸ oddEquationRange31 Q

theorem oddFibre_killed31 (Q : Label f) (y : oddFibre31 Q) : f • y = 0 := by
  obtain ⟨z,rfl⟩ := (oddEquationRange31 Q).mkQ_surjective y
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,rfl⟩

def cokerToOddFibre31 (Q : Label f) : Q.down.cok →ₗ[B] oddFibre31 Q :=
  (LinearMap.range Q.down.d₁).mapQ (oddEquationRange31 Q) Q.down.d₀ (by
    rintro _ ⟨y,rfl⟩
    exact ⟨y,(Q.down.odd_sq y).symm⟩)

def oddFibreToCoker31 (h : ((literal φ f).dg.hom Q T).X (-1)) : oddFibre31 Q →ₗ[B] T.down.cok :=
  (oddEquationRange31 Q).liftQ
    (((LinearMap.range T.down.d₁).mkQ).comp (literalBoundaryOddBlock31 φ h)) (by
      rintro _ ⟨y,rfl⟩
      change (LinearMap.range T.down.d₁).mkQ (literalBoundaryOddBlock31 φ h (f • y)) = 0
      rw [map_smul,map_smul]
      exact T.down.killed _)

theorem literalBoundary_factors31 (h : ((literal φ f).dg.hom Q T).X (-1)) :
    literalClosedToCoker31 φ (literalBoundaryCycle31 φ h) =
      (oddFibreToCoker31 φ h).comp (cokerToOddFibre31 Q) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective z
  rw [literalClosedToCoker_mk31,literalBoundary_even31,map_add]
  have he : (LinearMap.range T.down.d₁).mkQ (T.down.d₁ (literalBoundaryEvenBlock31 φ h y)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  calc
    _ = (LinearMap.range T.down.d₁).mkQ (literalBoundaryOddBlock31 φ h (Q.down.d₀ y)) := by
      rw [he,zero_add]
    _ = _ := rfl

#print axioms literalBoundaryCycle31
#print axioms literalBoundary_raw31
#print axioms literalBoundary_even31
#print axioms oddFibre_killed31
#print axioms cokerToOddFibre31
#print axioms oddFibreToCoker31
#print axioms literalBoundary_factors31
end HigherReconstruction.PointRecovery.Morita.Z2
end
