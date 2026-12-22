import D5ActualCartanUniversalOrbitLaws

/-! Unit evaluation of the actual positive orbit gives a genuine
Cartan-family automorphism. Its inverse is evaluation at the
inverse unit, by the checked parameter law on the same coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable (K : Type u) [Field K]

abbrev actualCartanUniversalGroundRing : K →+* ActualCartanUniversalRing K :=
  actualCartanUniversalPointGround (RingHom.id (ActualCartanUniversalRing K))

def actualCartanUniversalDilation (s : K) : ActualCartanUniversalRing K →+* ActualCartanUniversalRing K :=
  actualCartanUniversalOrbitValue (RingHom.id (ActualCartanUniversalRing K)) (actualCartanUniversalGroundRing K s)

theorem actualCartanUniversalDilation_ground (s a : K) :
    actualCartanUniversalDilation K s (actualCartanUniversalGroundRing K a) =
      actualCartanUniversalGroundRing K a :=
  DFunLike.congr_fun
    (actualCartanUniversalOrbitValue_read_ground (RingHom.id (ActualCartanUniversalRing K))
      (actualCartanUniversalGroundRing K s)) a

theorem actualCartanUniversalDilation_one :
    actualCartanUniversalDilation K 1 = RingHom.id (ActualCartanUniversalRing K) := by
  unfold actualCartanUniversalDilation
  rw [map_one, actualCartanUniversalOrbitValue_one]

theorem actualCartanUniversalDilation_comp (s t : K) :
    (actualCartanUniversalDilation K s).comp (actualCartanUniversalDilation K t) =
      actualCartanUniversalDilation K (t * s) := by
  have h := actualCartanUniversalOrbitValue_natural (RingHom.id (ActualCartanUniversalRing K))
    (actualCartanUniversalDilation K s) (actualCartanUniversalGroundRing K t)
  rw [RingHom.comp_id, actualCartanUniversalDilation_ground] at h
  calc
    _ = actualCartanUniversalOrbitValue (actualCartanUniversalDilation K s)
        (actualCartanUniversalGroundRing K t) := h
    _ = actualCartanUniversalOrbitValue (RingHom.id (ActualCartanUniversalRing K))
        (actualCartanUniversalGroundRing K t * actualCartanUniversalGroundRing K s) :=
      actualCartanUniversalOrbitValue_mul (RingHom.id (ActualCartanUniversalRing K))
        (actualCartanUniversalGroundRing K s) (actualCartanUniversalGroundRing K t)
    _ = _ := congrArg (actualCartanUniversalOrbitValue (RingHom.id (ActualCartanUniversalRing K)))
      (map_mul (actualCartanUniversalGroundRing K) t s).symm

def actualCartanUniversalUnitDilation (s : Kˣ) :
    ActualCartanUniversalRing K ≃+* ActualCartanUniversalRing K where
  toFun := actualCartanUniversalDilation K s
  invFun := actualCartanUniversalDilation K (s⁻¹ : Kˣ)
  left_inv a := by
    have h := actualCartanUniversalDilation_comp K (s⁻¹ : Kˣ) s
    have hz : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := by simp
    rw [hz, actualCartanUniversalDilation_one] at h
    exact DFunLike.congr_fun h a
  right_inv a := by
    have h := actualCartanUniversalDilation_comp K s (s⁻¹ : Kˣ)
    have hz : ((s⁻¹ : Kˣ) : K) * (s : K) = 1 := by simp
    rw [hz, actualCartanUniversalDilation_one] at h
    exact DFunLike.congr_fun h a
  map_mul' := (actualCartanUniversalDilation K s).map_mul
  map_add' := (actualCartanUniversalDilation K s).map_add

theorem actualCartanUniversalOrbitValue_unit {A : Type v} [CommRing A]
    (f : ActualCartanUniversalRing K →+* A) (s : Kˣ) :
    actualCartanUniversalOrbitValue f (actualCartanUniversalPointGround f (s : K)) =
      f.comp (actualCartanUniversalUnitDilation K s).toRingHom := by
  have h := actualCartanUniversalOrbitValue_natural (RingHom.id (ActualCartanUniversalRing K))
    f (actualCartanUniversalGroundRing K (s : K))
  rw [RingHom.comp_id] at h
  exact h.symm

#print axioms actualCartanUniversalDilation_comp
#print axioms actualCartanUniversalUnitDilation
#print axioms actualCartanUniversalOrbitValue_unit
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
