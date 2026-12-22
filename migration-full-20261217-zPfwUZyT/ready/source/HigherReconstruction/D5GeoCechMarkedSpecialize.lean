import HigherReconstruction.D5GeoCechColumnQuotient

/-! Restrict the actual marked reduction of the tilting algebra to its
two-idempotent column. The reduced column is induced by the same t quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R S Γ Δ : Type u} [CommRing R] [CommRing S]
  [Ring Γ] [Algebra R Γ] [Ring Δ] [Algebra S Δ]

structure MarkedSpecialization (f : FibreMap R S) where
  red : Γ →+* Δ
  scalars : ∀ r : R, red (algebraMap R Γ r) = algebraMap S Δ (f.q r)
  onto : Function.Surjective red
  kernel : ∀ x, red x = 0 ↔ ∃ y, f.t • y = x

variable {f : FibreMap R S} (p : MarkedSpecialization (Γ:=Γ) (Δ:=Δ) f)
  (a b : Γ) (aa : a*a=a) (bb : b*b=b)

def MarkedSpecialization.columnMap :
    fixed (R:=R) a b →ₛₗ[f.q] fixed (R:=S) (p.red a) (p.red b) where
  toFun x := ⟨p.red x.val, (mem_fixed _ _ _).mpr (by
    rw [←map_mul,←map_mul,(mem_fixed a b _).mp x.property])⟩
  map_add' x y := Subtype.ext (map_add p.red x.val y.val)
  map_smul' r x := Subtype.ext (by
    change p.red (r • x.val) = f.q r • p.red x.val
    rw [Algebra.smul_def,map_mul,p.scalars,Algebra.smul_def])

include aa bb in
theorem MarkedSpecialization.column_onto : Function.Surjective (p.columnMap a b) := by
  intro x
  obtain ⟨y,hy⟩ := p.onto x.val
  have h : a*(a*y*b)*b = a*y*b := by
    calc
      _ = (a*a)*y*(b*b) := by simp only [mul_assoc]
      _ = _ := by rw [aa,bb]
  refine ⟨⟨a*y*b,(mem_fixed _ _ _).mpr h⟩,Subtype.ext ?_⟩
  change p.red (a*y*b) = x.val
  rw [map_mul,map_mul,hy]
  exact (mem_fixed _ _ _).mp x.property

include aa bb in
theorem MarkedSpecialization.column_kernel (x : fixed (R:=R) a b) :
    p.columnMap a b x = 0 ↔ ∃ y : fixed (R:=R) a b, f.t • y = x := by
  constructor
  · intro h
    have z : p.red x.val = 0 := congrArg Subtype.val h
    obtain ⟨y,hy⟩ := (p.kernel _).mp z
    have hv : a*(a*y*b)*b = a*y*b := by
      calc
        _ = (a*a)*y*(b*b) := by simp only [mul_assoc]
        _ = _ := by rw [aa,bb]
    refine ⟨⟨a*y*b,(mem_fixed _ _ _).mpr hv⟩,Subtype.ext ?_⟩
    change f.t • (a*y*b) = x.val
    rw [←sand_apply (R:=R) a b y,←map_smul,hy,sand_apply (R:=R)]
    exact (mem_fixed _ _ _).mp x.property
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    exact (p.kernel _).mpr ⟨y.val,rfl⟩

#print axioms MarkedSpecialization.column_onto
#print axioms MarkedSpecialization.column_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
