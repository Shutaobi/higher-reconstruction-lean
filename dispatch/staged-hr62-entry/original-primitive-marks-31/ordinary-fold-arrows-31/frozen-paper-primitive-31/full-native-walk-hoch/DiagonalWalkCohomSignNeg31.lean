import HigherReconstruction.DiagonalCohomology

/-! Changing only the global sign of a cochain differential gives
the same cycle representatives, boundaries, and quotient classes.
In particular there is no degreewise sign on the chosen unit. -/

noncomputable section
namespace HigherReconstruction.DiagonalClasses
open DiagonalTower DiagonalEnriched
universe u v
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 1230000
set_option synthInstance.maxHeartbeats 145000

def cochainNegDiff31 (D : Cochain.{u,v} R) : Cochain.{u,v} R where
  X := D.X
  d n := -D.d n
  dd n x := by
    change -(D.d (n+1) (-(D.d n x)))=0
    rw [map_neg,neg_neg,D.dd]

def cycleNegTo31 (D : Cochain.{u,v} R) (n : ℤ) : cycles (cochainNegDiff31 D) n →ₗ[R] cycles D n where
  toFun x := ⟨x.val,by
    have h : -(D.d n x.val)=0 := x.property
    exact neg_eq_zero.mp h⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def cycleNegFrom31 (D : Cochain.{u,v} R) (n : ℤ) : cycles D n →ₗ[R] cycles (cochainNegDiff31 D) n where
  toFun x := ⟨x.val,by
    change -(D.d n x.val)=0
    rw [show D.d n x.val=0 from x.property,neg_zero]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem boundariesNegDiff31 (D : Cochain.{u,v} R) (n : ℤ) :
    boundaries (cochainNegDiff31 D) n=boundaries D n := by
  obtain ⟨m,e⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  subst n
  apply Submodule.ext
  intro x
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (boundary_at (D:=cochainNegDiff31 D) (n:=m) x).mp h
    exact (boundary_at (D:=D) (n:=m) x).mpr ⟨-z,(map_neg _ _).trans hz⟩
  · intro h
    obtain ⟨z,hz⟩ := (boundary_at (D:=D) (n:=m) x).mp h
    refine (boundary_at (D:=cochainNegDiff31 D) (n:=m) x).mpr ⟨-z,?_⟩
    change -(D.d m (-z))=x
    rw [map_neg,neg_neg,hz]

def cohomNegTo31 (D : Cochain.{u,v} R) (n : ℤ) : H (cochainNegDiff31 D) n →ₗ[R] H D n :=
  (exacts (cochainNegDiff31 D) n).mapQ (exacts D n) (cycleNegTo31 D n) (fun z hz => by
    change z.val ∈ boundaries D n
    have h : z.val ∈ boundaries (cochainNegDiff31 D) n := hz
    exact (boundariesNegDiff31 D n) ▸ h)

def cohomNegFrom31 (D : Cochain.{u,v} R) (n : ℤ) : H D n →ₗ[R] H (cochainNegDiff31 D) n :=
  (exacts D n).mapQ (exacts (cochainNegDiff31 D) n) (cycleNegFrom31 D n) (fun z hz => by
    change z.val ∈ boundaries (cochainNegDiff31 D) n
    rw [boundariesNegDiff31 D n]
    exact hz)

def cohomSignNegEquiv31 (D : Cochain.{u,v} R) (n : ℤ) : H (cochainNegDiff31 D) n ≃ₗ[R] H D n where
  toFun := cohomNegTo31 D n
  invFun := cohomNegFrom31 D n
  map_add' := map_add (cohomNegTo31 D n)
  map_smul' := map_smul (cohomNegTo31 D n)
  left_inv x := by
    obtain ⟨c,rfl⟩ := (exacts (cochainNegDiff31 D) n).mkQ_surjective x
    change cls (cochainNegDiff31 D) n (cycleNegFrom31 D n (cycleNegTo31 D n c))=
      cls (cochainNegDiff31 D) n c
    exact congrArg (cls (cochainNegDiff31 D) n) (Subtype.ext rfl)
  right_inv x := by
    obtain ⟨c,rfl⟩ := (exacts D n).mkQ_surjective x
    change cls D n (cycleNegTo31 D n (cycleNegFrom31 D n c))=cls D n c
    exact congrArg (cls D n) (Subtype.ext rfl)

theorem cohomSignNegEquiv_class31 (D : Cochain.{u,v} R) (n : ℤ) (z : cycles (cochainNegDiff31 D) n) :
    cohomSignNegEquiv31 D n (cls (cochainNegDiff31 D) n z)=cls D n (cycleNegTo31 D n z) := rfl

#print axioms boundariesNegDiff31
#print axioms cohomNegTo31
#print axioms cohomNegFrom31
#print axioms cohomSignNegEquiv31
#print axioms cohomSignNegEquiv_class31
end HigherReconstruction.DiagonalClasses
end
