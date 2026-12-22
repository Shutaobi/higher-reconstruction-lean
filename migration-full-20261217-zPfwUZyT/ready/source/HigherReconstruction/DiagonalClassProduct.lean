import HigherReconstruction.DiagonalCohomology
import HigherReconstruction.DiagonalResolutionProduct

/-!
# Composition on the genuine quotient, independent of representatives

The derived endomorphism product is the ordinary composition on H End(J),
not a product transported from the answer to be proved.
-/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {D E : Cochain.{u,v} Λ}
    {Q : Source.{u,v,0} Λ} {M N P : ModuleR Q} {n m t : ℤ}

def pick (D : Cochain.{u,v} Λ) (n : ℤ) (x : H D n) : cycles D n :=
  Classical.choose ((exacts D n).mkQ_surjective x)

theorem cls_pick (x : H D n) : cls D n (pick D n x) = x :=
  Classical.choose_spec ((exacts D n).mkQ_surjective x)

theorem congr_two {C : Cochain.{u,v} Λ} (b : cycles D n → cycles E m → cycles C t)
    (left : ∀ x x' y, x.val-x'.val ∈ boundaries D n →
      (b x y).val-(b x' y).val ∈ boundaries C t)
    (right : ∀ x y y', y.val-y'.val ∈ boundaries E m →
      (b x y).val-(b x y').val ∈ boundaries C t)
    {x x' : cycles D n} {y y' : cycles E m}
    (hx : cls D n x = cls D n x') (hy : cls E m y = cls E m y') :
    cls C t (b x y) = cls C t (b x' y') :=
  ((cls_eq _ _).mpr (left x x' y ((cls_eq _ _).mp hx))).trans
    ((cls_eq _ _).mpr (right x' y y' ((cls_eq _ _).mp hy)))

def cMult (x : cycles (maps N P) n) (y : cycles (maps M N) m) :
    cycles (maps M P) (n+m) :=
  ⟨times rfl x.val y.val,times_closed rfl x.property y.property⟩

def mult (x : H (maps N P) n) (y : H (maps M N) m) : H (maps M P) (n+m) :=
  cls (maps M P) (n+m) (cMult (pick (maps N P) n x) (pick (maps M N) m y))

theorem mult_cls (x : cycles (maps N P) n) (y : cycles (maps M N) m) :
    mult (cls (maps N P) n x) (cls (maps M N) m y) = cls (maps M P) (n+m) (cMult x y) := by
  apply congr_two cMult _ _ (cls_pick (cls (maps N P) n x)) (cls_pick (cls (maps M N) m y))
  · intro a a' b ha
    exact boundary_times rfl ha b.property
  · intro a b b' hb
    exact (by
      change times rfl a.val b.val - times rfl a.val b'.val ∈ _
      rw [← times_sub]
      exact times_boundary rfl a.property hb)

def idClass (M : ModuleR Q) : H (maps M M) 0 :=
  cls (maps M M) 0 ⟨one M,closed_d _⟩

variable (R : Resolution M)

theorem cls_represents (x : cycles (maps M M) n) (z : cycles (maps R.J R.J) n) :
    Represents R x.val z.val ↔
      cls (maps M R.J) n ⟨times (zero_add n) (closedMap R.unit) x.val,
        times_closed _ (closed_d _) x.property⟩ =
      onH (out R) n (cls (maps R.J R.J) n z) := by
  rw [onH_cls,cls_eq]
  exact ⟨fun h => h.2.2,fun e => ⟨x.property,z.property,e⟩⟩

#print axioms mult_cls
#print axioms cls_represents
end
end HigherReconstruction.DiagonalClasses
