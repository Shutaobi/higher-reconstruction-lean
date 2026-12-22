import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! The actual graded Leibniz identity on a literal Hom shows that a
scalar null-homotopy at the target kills every cycle class. Both the
scalar on the identity and the multiplication by that same scalar on
the cycle are read in the unchanged native parity matrix slots. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights DiagonalEnriched
open DiagonalClasses (cls cls_eq)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {F : A}
private abbrev literalEndScalarTable21 (φ : k →+* A) (F : A) := (literal φ F).dg
local notation "L₀" => literalEndScalarTable21 φ F
variable {X Y : Label F} {n : ℤ}

def literalEndScalarMultiple21 (a : A) (z : ((L₀).hom X Y).X n) :
    ((L₀).hom X Y).X n :=
  let x := literalMatrixToSlot31 φ X Y n z
  literalMatrixFromSlot31 φ X Y n ⟨a • x.val,Submodule.smul_mem _ a x.property⟩

theorem literalEndScalarMultiple_raw21 (a : A) (z : ((L₀).hom X Y).X n) :
    raw φ (literalEndScalarMultiple21 φ a z) = a • raw φ z := by
  simp only [literalEndScalarMultiple21,literalMatrixFromSlot_raw31,literalMatrixToSlot_val31]

open scoped Classical in
theorem literalEndScalarBoundaryRaw21 (a : A) (h : ((L₀).hom Y Y).X (-1))
    (hh : raw φ (((L₀).hom Y Y).d (-1) h) = a • (1 : Matrix Y.down.size.idx Y.down.size.idx A))
    (z : (L₀).ZMap X Y (n+1)) :
    raw φ (((L₀).hom X Y).d n ((L₀).m (show (-1:ℤ)+(n+1)=n by omega) h z.val)) =
      a • raw φ z.val := by
  let e : (-1:ℤ)+(n+1)=n := by omega
  have hz : ((L₀).hom X Y).d (n+1) z.val = 0 := z.property
  have hcomp : ((L₀).hom X Y).d n ((L₀).m e h z.val) =
      (L₀).m (zero_add (n+1)) (((L₀).hom Y Y).d (-1) h) z.val := by
    simpa only [hz,map_zero,twist_zero,add_zero] using (L₀).leibniz e h z.val
  calc
    _ = raw φ ((L₀).m (zero_add (n+1)) (((L₀).hom Y Y).d (-1) h) z.val) :=
      congrArg (raw φ (q:=X) (r:=Y) (n:=n+1)) hcomp
    _ = _ := by rw [entry_mul,hh,Matrix.smul_mul,Matrix.one_mul]

open scoped Classical in
theorem literalEndScalarBoundary_ofNull21 (a : A) (h : ((L₀).hom Y Y).X (-1))
    (hh : raw φ (((L₀).hom Y Y).d (-1) h) = a • (1 : Matrix Y.down.size.idx Y.down.size.idx A))
    (z : (L₀).ZMap X Y (n+1)) :
    ((L₀).hom X Y).d n ((L₀).m (show (-1:ℤ)+(n+1)=n by omega) h z.val) =
      literalEndScalarMultiple21 φ a z.val :=
  literalMatrixRaw_injective31 φ X Y (n+1)
    ((literalEndScalarBoundaryRaw21 φ a h hh z).trans (literalEndScalarMultiple_raw21 φ a z.val).symm)

open scoped Classical in
def literalEndScalarBoundaryCycle21 (a : A) (h : ((L₀).hom Y Y).X (-1))
    (hh : raw φ (((L₀).hom Y Y).d (-1) h) = a • (1 : Matrix Y.down.size.idx Y.down.size.idx A))
    (z : (L₀).ZMap X Y n) : (L₀).ZMap X Y n := by
  refine ⟨literalEndScalarMultiple21 φ a z.val,?_⟩
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  rw [← literalEndScalarBoundary_ofNull21 φ a h hh z,((L₀).hom X Y).dd]

open scoped Classical in
theorem literalEndScalarBoundaryClass_zero21 (a : A) (h : ((L₀).hom Y Y).X (-1))
    (hh : raw φ (((L₀).hom Y Y).d (-1) h) = a • (1 : Matrix Y.down.size.idx Y.down.size.idx A))
    (z : (L₀).ZMap X Y n) :
    cls ((L₀).hom X Y) n (literalEndScalarBoundaryCycle21 φ a h hh z) = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  have e : cls ((L₀).hom X Y) (m+1) (0 : (L₀).ZMap X Y (m+1)) = 0 := map_zero _
  rw [← e]
  apply (cls_eq _ _).mpr
  change literalEndScalarMultiple21 φ a z.val - (0 : ((L₀).hom X Y).X (m+1)) ∈
    boundaries ((L₀).hom X Y) (m+1)
  rw [sub_zero]
  exact (boundary_at _).mpr ⟨_,literalEndScalarBoundary_ofNull21 φ a h hh z⟩

#print axioms literalEndScalarMultiple_raw21
#print axioms literalEndScalarBoundaryRaw21
#print axioms literalEndScalarBoundary_ofNull21
#print axioms literalEndScalarBoundaryCycle21
#print axioms literalEndScalarBoundaryClass_zero21
end HigherReconstruction.PointRecovery.Morita.Z2
end
