import D5ActualOriginalKMExtendedMoment
import HigherReconstruction.GKExtended

/-! The full fixed affine diagram specializes to the undeformed
affine preprojective relations whenever the true six moment
scalars vanish. This is preservation of the specified relations,
not initiality for a new target algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
open Edge
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v
variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {b : Weyl.Vec R}
variable {S T : Type v} [CommRing S] [Ring T] [Algebra S T]

private theorem mapMomentSmul_zero (f : A →+* T)
    (killed : ∀ j, f (algebraMap R A (actualD5AffineMoment b j)) = 0)
    (j : Option (Fin 5)) (x : A) :
    f (actualD5AffineMoment b j • x) = 0 := by
  rw [Algebra.smul_def, map_mul, killed, zero_mul]

private theorem mapNegMomentSmul_zero (f : A →+* T)
    (killed : ∀ j, f (algebraMap R A (actualD5AffineMoment b j)) = 0)
    (j : Option (Fin 5)) (x : A) :
    f (-(actualD5AffineMoment b j) • x) = 0 := by
  rw [neg_smul, map_neg, mapMomentSmul_zero f killed, neg_zero]

def specializeVanishingMoments (D : Extended b A) (f : A →+* T)
    (killed : ∀ j, f (algebraMap R A (actualD5AffineMoment b j)) = 0) :
    Extended (0 : Weyl.Vec S) T where
  E j := f (D.E j)
  X a := f (D.X a)
  U := f D.U
  Z := f D.Z
  ortho j k := by
    by_cases h : j = k
    · subst k
      simpa only [map_mul, if_pos rfl] using congrArg f (D.ortho j j)
    · simpa only [map_mul, if_neg h, map_zero] using congrArg f (D.ortho j k)
  source a := by simpa only [map_mul] using congrArg f (D.source a)
  target a := by simpa only [map_mul] using congrArg f (D.target a)
  sourceU := by simpa only [map_mul] using congrArg f D.sourceU
  targetU := by simpa only [map_mul] using congrArg f D.targetU
  sourceZ := by simpa only [map_mul] using congrArg f D.sourceZ
  targetZ := by simpa only [map_mul] using congrArg f D.targetZ
  extra := by
    have e : f (D.U * D.Z) = f (actualD5AffineMoment b none • D.E none) := congrArg f D.extra
    rw [map_mul, mapMomentSmul_zero f killed] at e
    simpa using e
  first := by
    have e : f (D.X u₁ * D.X v₁) = f (actualD5AffineMoment b (some 0) • D.E (some 0)) := congrArg f D.first
    rw [map_mul, mapMomentSmul_zero f killed] at e
    simpa using e
  second := by
    have e : f (D.X u₂ * D.X v₂ - D.X v₁ * D.X u₁ - D.Z * D.U) =
        f (actualD5AffineMoment b (some 1) • D.E (some 1)) := congrArg f D.second
    simp only [map_sub, map_mul, mapMomentSmul_zero f killed] at e
    simpa using e
  fork := by
    have e : f (D.X Edge.plus * D.X qplus + D.X Edge.minus * D.X qminus - D.X v₂ * D.X u₂) =
        f (actualD5AffineMoment b (some 2) • D.E (some 2)) := congrArg f D.fork
    simp only [map_add, map_sub, map_mul, mapMomentSmul_zero f killed] at e
    simpa using e
  pos := by
    have e : f (D.X qplus * D.X Edge.plus) = f (-(actualD5AffineMoment b (some 3)) • D.E (some 3)) :=
      congrArg f D.pos
    rw [map_mul, mapNegMomentSmul_zero f killed] at e
    simpa using e
  neg := by
    have e : f (D.X qminus * D.X Edge.minus) = f (-(actualD5AffineMoment b (some 4)) • D.E (some 4)) :=
      congrArg f D.neg
    rw [map_mul, mapNegMomentSmul_zero f killed] at e
    simpa using e
  one := by simpa only [map_add, map_one] using congrArg f D.one

theorem specializeVanishingMoments_reads (D : Extended b A) (f : A →+* T)
    (killed : ∀ j, f (algebraMap R A (actualD5AffineMoment b j)) = 0) :
    (∀ j, (D.specializeVanishingMoments (S:=S) f killed).E j = f (D.E j)) ∧
    (∀ a, (D.specializeVanishingMoments (S:=S) f killed).X a = f (D.X a)) ∧
    (D.specializeVanishingMoments (S:=S) f killed).U = f D.U ∧
    (D.specializeVanishingMoments (S:=S) f killed).Z = f D.Z :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

#print axioms specializeVanishingMoments
#print axioms specializeVanishingMoments_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
end
