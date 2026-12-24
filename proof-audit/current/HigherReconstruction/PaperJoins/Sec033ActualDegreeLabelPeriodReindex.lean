import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldReunfoldAllGradedArrays
import HigherReconstruction.PeifferCountPacket

/-! Reindex the SAME chosen full Laurent/Clifford homogeneous basis by
integer degree, as required by the original countable Packet. Labels
are independent of scalar coefficients; the q residue and period shift
are not changed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open HigherReconstruction.BarTriangular HigherReconstruction.Characteristic.Unfold
open scoped Classical
variable {k : Type*} {A : Type} [Field k]
set_option maxHeartbeats 850000

def ActualDegreeLabel33 (d : Bool) (g : A→ℤ) (n : ℤ) :=
  {a : A×ℤ // wt d g a=n-1}

instance actualDegreeLabelFinite33 [Finite A] (d : Bool) (g : A→ℤ) (n : ℤ) :
    Finite (ActualDegreeLabel33 d g n) := by
  apply Finite.of_injective (fun a : ActualDegreeLabel33 d g n => a.val.1)
  intro a b h
  change a.val.1=b.val.1 at h
  apply Subtype.ext
  apply Prod.ext h
  have ha := a.property
  have hb := b.property
  cases d <;> simp only [wt,step] at ha hb <;> rw [h] at ha <;> omega

instance actualDegreeLabelFintype33 [Finite A] (d : Bool) (g : A→ℤ) (n : ℤ) :
    Fintype (ActualDegreeLabel33 d g n) := Fintype.ofFinite _

def actualDegreeLabelEquiv33 (d : Bool) (g : A→ℤ) :
    (Sigma (ActualDegreeLabel33 d g)) ≃ A×ℤ where
  toFun a := a.2.val
  invFun a := ⟨wt d g a+1,⟨a,by omega⟩⟩
  left_inv a := by
    rcases a with ⟨n,⟨a,ha⟩⟩
    have h : wt d g a+1=n := by omega
    refine Sigma.ext h ?_
    subst n
    rfl
  right_inv a := rfl

theorem actualDegreeLabel_grade33 (d : Bool) (g : A→ℤ)
    (a : Sigma (ActualDegreeLabel33 d g)) :
    wt d g (actualDegreeLabelEquiv33 d g a)=susp (ActualDegreeLabel33 d g) a :=
  a.2.property

/-- The field-independent canonical period action on the actual basis. -/
def actualDegreeLabelShift33 (d : Bool) (g : A→ℤ) (p : ℤ)
    (a : Sigma (ActualDegreeLabel33 d g)) : Sigma (ActualDegreeLabel33 d g) :=
  let E := actualDegreeLabelEquiv33 d g
  E.symm ((E a).1,(E a).2+factor d*p)

theorem actualDegreeLabelShift_value33 (d : Bool) (g : A→ℤ) (p : ℤ)
    (a : Sigma (ActualDegreeLabel33 d g)) :
    actualDegreeLabelEquiv33 d g (actualDegreeLabelShift33 d g p a) =
      ((actualDegreeLabelEquiv33 d g a).1,(actualDegreeLabelEquiv33 d g a).2+factor d*p) :=
  (actualDegreeLabelEquiv33 d g).apply_symm_apply _

theorem actualDegreeLabelShift_grade33 (d : Bool) (g : A→ℤ) (p : ℤ)
    (a : Sigma (ActualDegreeLabel33 d g)) :
    susp (ActualDegreeLabel33 d g) (actualDegreeLabelShift33 d g p a) =
      susp (ActualDegreeLabel33 d g) a+2*p := by
  rw [←actualDegreeLabel_grade33 d g (actualDegreeLabelShift33 d g p a),
    actualDegreeLabelShift_value33,←actualDegreeLabel_grade33 d g a]
  let z := actualDegreeLabelEquiv33 d g a
  have hsf : step d * factor d = 2 := by cases d <;> rfl
  change g z.1 + step d * (z.2 + factor d * p) =
    g z.1 + step d * z.2 + 2 * p
  rw [mul_add, ← mul_assoc, hsf]
  omega

theorem actualDegreeLabelShift_zero33 (d : Bool) (g : A→ℤ)
    (a : Sigma (ActualDegreeLabel33 d g)) : actualDegreeLabelShift33 d g 0 a=a := by
  apply (actualDegreeLabelEquiv33 d g).injective
  rw [actualDegreeLabelShift_value33,mul_zero,add_zero]

theorem actualDegreeLabelShift_add33 (d : Bool) (g : A→ℤ)
    (p q : ℤ) (a : Sigma (ActualDegreeLabel33 d g)) :
    actualDegreeLabelShift33 d g q (actualDegreeLabelShift33 d g p a) =
      actualDegreeLabelShift33 d g (p+q) a := by
  apply (actualDegreeLabelEquiv33 d g).injective
  rw [actualDegreeLabelShift_value33,actualDegreeLabelShift_value33,actualDegreeLabelShift_value33]
  simp only [mul_add,add_assoc]

theorem actualDegreeLabelShift_relabel33 (d : Bool) (g : A→ℤ) (p : ℤ)
    (x : Letters k (A×ℤ)) :
    (Finsupp.domLCongr (actualDegreeLabelEquiv33 d g).symm :
      Letters k (A×ℤ) ≃ₗ[k] Letters k (Sigma (ActualDegreeLabel33 d g)))
      (Characteristic.Unfold.shift (factor d*p) x) =
      Finsupp.lmapDomain k k (actualDegreeLabelShift33 d g p)
        ((Finsupp.domLCongr (actualDegreeLabelEquiv33 d g).symm :
          Letters k (A×ℤ) ≃ₗ[k] Letters k (Sigma (ActualDegreeLabel33 d g))) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [shift_single,Finsupp.domLCongr_single,Finsupp.domLCongr_single,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    simp [actualDegreeLabelShift33]

#print axioms actualDegreeLabelEquiv33
#print axioms actualDegreeLabelShift_grade33
#print axioms actualDegreeLabelShift_add33
#print axioms actualDegreeLabelShift_relabel33
end HigherReconstruction.ContactDescent.Small.Bridge
