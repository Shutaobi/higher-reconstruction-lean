import HigherReconstruction.D5GeoPointFork
import HigherReconstruction.D5GeoCentral

/-! The detour term in the marked time change survives reduction modulo t.
    No dimension or MOV calculation enters this nonvanishing check. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.ForkTest
open GenericDoubleRoot Singular Edge Disk
universe u
variable {K : Type u} [Field K]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] Fibre.residue

theorem testMap (c : K) (L : Type u) [CommRing L] [Algebra (Base K) L]
    (van : ∀ i, algebraMap (Base K) L (Weyl.diskArc c i) = (0 : Weyl.Vec L) i)
    {B : Type u} [Ring B] [Algebra L B]
    (P : Diagram (0 : Weyl.Vec L) B) (hp : Full P) :
    ∃ f : Disk.Quot c →+* B,
      (∀ r : Base K, ∀ y, f (r • y) = algebraMap (Base K) L r • f y) ∧
      f (cycle c) = ((P.X u₁ * P.X u₂) * (P.X Edge.plus * P.X qplus)) * (P.X v₂ * P.X v₁) := by
  letI : Algebra (Base K) B := Algebra.compHom B (algebraMap (Base K) L)
  letI : IsScalarTower (Base K) L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let H : Diagram (Weyl.diskArc c) B := forget van P
  let h : Full H := hp
  let D := diagram (ideal K) (Weyl.diskArc c)
  let f := (disk_ordinary c).lift H h
  have a (l : Edge) : f (D.X l) = P.X l := (disk_ordinary c).lift_a H h l
  have sm (u : Base K) (y : Disk.Quot c) : f (u • y) = algebraMap (Base K) L u • f y := by
    rw [map_smul,IsScalarTower.algebraMap_smul]
  have b (u : Base K) (hu : algebraMap (Base K) L u = 0) (y : Disk.Quot c) :
      f (u • y) = 0 := by rw [sm,hu,zero_smul]
  have rp : algebraMap (Base K) L (Diagram.rp half (Weyl.diskArc c)) = 0 := by
    rw [Diagram.rp,map_mul,map_sub,van,van,Pi.zero_apply,Pi.zero_apply,sub_self,mul_zero]
  have gm : algebraMap (Base K) L (Diagram.γ (Weyl.diskArc c)) = 0 := by
    rw [Diagram.γ,map_mul,map_sub (algebraMap (Base K) L) (Weyl.diskArc c 0),
      van,van,Pi.zero_apply,Pi.zero_apply,sub_self,mul_zero]
  refine ⟨f.toRingHom, sm, ?_⟩
  change f (D.z half) = _
  rw [Diagram.z,map_sub,b _ gm,sub_zero,Diagram.p,Diagram.q,Diagram.U,map_mul,map_mul,
    map_mul,map_add,b _ rp,add_zero,map_mul,map_mul,a,a,a,a,a,a]

theorem read_cycle (c : K) (L : Type u) [CommRing L] [Algebra (Base K) L]
    (van : ∀ i, algebraMap (Base K) L (Weyl.diskArc c i) = (0 : Weyl.Vec L) i) :
    ∃ f : Disk.Quot c →+* End L,
      (∀ r : Base K, ∀ y, f (r • y) = algebraMap (Base K) L r • f y) ∧
      f (cycle c) = r L 1 0 := by
  obtain ⟨f,sm,w⟩ := testMap c L van (test L) (full L)
  refine ⟨f,sm,?_⟩
  rw [w]
  simp [test,x,rr]

theorem eval (L : Type u) [CommRing L] (a : L) (h : a • r L 1 0 = 0) : a = 0 := by
  have q := congrArg (fun b : End L => b (fun _ => 1) 1) h
  simpa [ra] using q

theorem survives (c : K) : ¬∃ b, cycle c = (t : Base K) • b := by
  obtain ⟨f,sm,h⟩ := read_cycle c K (Fibre.vanishes c)
  rintro ⟨b,e⟩
  have ht : algebraMap (Base K) K t = 0 := PowerSeries.constantCoeff_X
  rw [e,sm,ht,zero_smul] at h
  have q := congrArg (fun a : End K => a (fun _ => 1) 1) h
  simp [ra] at q

theorem nonzero (c : K) : cycle c ≠ 0 :=
  fun h => survives c ⟨0,by rw [smul_zero,h]⟩

/-- The t² bound is sharp even before taking the actual geometric chart. -/
theorem annihilator [CharZero K] (c : K) (u : Base K) :
    u • cycle c = 0 ↔ (t : Base K)^2 ∣ u := by
  constructor
  · let I : Ideal (Base K) := Ideal.span {(t : Base K)^2}
    have eq (a : Base K) : algebraMap (Base K) (Base K ⧸ I) a = 0 ↔ (t : Base K)^2 ∣ a :=
      (Ideal.Quotient.eq_zero_iff_mem (I:=I)).trans Ideal.mem_span_singleton
    obtain ⟨f,sm,h⟩ := read_cycle c (Base K ⧸ I) (fun i => (eq _).mpr (Disk.divides c i))
    intro e
    have j := congrArg f e
    rw [sm,h,map_zero] at j
    exact (eq u).mp (eval _ _ j)
  · rintro ⟨v,rfl⟩
    rw [mul_comm,mul_smul,killed,smul_zero]

#print axioms testMap
#print axioms eval
#print axioms read_cycle
#print axioms survives
#print axioms nonzero
#print axioms annihilator
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.ForkTest
