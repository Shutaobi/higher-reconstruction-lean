import HROriginalKMAffineCechTriangle
import HROriginalKMRelativeOpenCoverRanges

/-! Interpret the three affine pairs and the affine triple of a
diagram as actual open subspaces of its one ambient scheme.
Each face map checked here is the actual inclusion over X. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
open HROriginalKMRelativeOpenCoverRanges
universe u

theorem range_comp_open_pair {P A B X : Scheme.{u}} {l : P ⟶ A} {r : P ⟶ B}
    {f : A ⟶ X} {g : B ⟶ X} [IsOpenImmersion g] (T : IsPullback l r f g) :
    Set.range (l ≫ f).base = Set.range f.base ∩ Set.range g.base := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨⟨l.base p,rfl⟩,⟨r.base p,
      (congrArg (fun s : P ⟶ X => s.base p) T.w).symm⟩⟩
  · rintro ⟨⟨a,rfl⟩,ha⟩
    have ha' : a ∈ Set.range l.base := by
      rw [range_real_left_pullback T]
      exact ha
    obtain ⟨p,hp⟩ := ha'
    exact ⟨p,congrArg (fun t => f.base t) hp⟩

variable {X : Scheme.{u}} (T : Diagram X)

def Diagram.overAB : Spec T.AB ⟶ X := T.abA ≫ T.iA
def Diagram.overAD : Spec T.AD ⟶ X := T.adA ≫ T.iA
def Diagram.overBD : Spec T.BD ⟶ X := T.bdB ≫ T.iB
def Diagram.overTriple : Spec T.tripleRing ⟶ X := T.toA ≫ T.iA

theorem Diagram.overAB_snd : T.abB ≫ T.iB = T.overAB := T.pbAB.w.symm

theorem Diagram.triple_overAB : T.toAB ≫ T.overAB = T.overTriple :=
  (Category.assoc T.toAB T.abA T.iA).symm

theorem Diagram.triple_overAD : T.toAD ≫ T.overAD = T.overTriple :=
  (Category.assoc T.toAD T.adA T.iA).symm.trans
    (congrArg (fun t => t ≫ T.iA) T.triple_isPullback.w.symm)

theorem Diagram.triple_overBD : T.toBD ≫ T.overBD = T.overTriple := by
  calc
    _ = (T.toBD ≫ T.bdB) ≫ T.iB := (Category.assoc _ _ _).symm
    _ = T.toB ≫ T.iB := congrArg (fun t => t ≫ T.iB) T.toBD_fst
    _ = _ := T.triple_ab.symm

theorem Diagram.overAB_open [IsOpenImmersion T.iA] [IsOpenImmersion T.iB] :
    IsOpenImmersion T.overAB := by
  letI : IsOpenImmersion T.abA := open_real_left_pullback T.pbAB
  unfold Diagram.overAB
  infer_instance

theorem Diagram.overAD_open [IsOpenImmersion T.iA] [IsOpenImmersion T.iD] :
    IsOpenImmersion T.overAD := by
  letI : IsOpenImmersion T.adA := open_real_left_pullback T.pbAD
  unfold Diagram.overAD
  infer_instance

theorem Diagram.overBD_open [IsOpenImmersion T.iB] [IsOpenImmersion T.iD] :
    IsOpenImmersion T.overBD := by
  letI : IsOpenImmersion T.bdB := open_real_left_pullback T.pbBD
  unfold Diagram.overBD
  infer_instance

private theorem triangle_overAB_cartesian :
    IsPullback T.toAB (T.toAD ≫ T.adD) T.overAB T.iD :=
  T.triple_isPullback.paste_vert T.pbAD

theorem Diagram.overTriple_open [IsOpenImmersion T.iA] [IsOpenImmersion T.iB] [IsOpenImmersion T.iD] :
    IsOpenImmersion T.overTriple := by
  letI : IsOpenImmersion T.overAB := T.overAB_open
  letI : IsOpenImmersion T.toAB := open_real_left_pullback (triangle_overAB_cartesian T)
  rw [← T.triple_overAB]
  infer_instance

theorem Diagram.overAB_range [IsOpenImmersion T.iB] :
    Set.range T.overAB.base = Set.range T.iA.base ∩ Set.range T.iB.base :=
  range_comp_open_pair T.pbAB

theorem Diagram.overAD_range [IsOpenImmersion T.iD] :
    Set.range T.overAD.base = Set.range T.iA.base ∩ Set.range T.iD.base :=
  range_comp_open_pair T.pbAD

theorem Diagram.overBD_range [IsOpenImmersion T.iD] :
    Set.range T.overBD.base = Set.range T.iB.base ∩ Set.range T.iD.base :=
  range_comp_open_pair T.pbBD

theorem Diagram.overTriple_range [IsOpenImmersion T.iB] [IsOpenImmersion T.iD] :
    Set.range T.overTriple.base = (Set.range T.iA.base ∩ Set.range T.iB.base) ∩ Set.range T.iD.base := by
  rw [← T.triple_overAB,range_comp_open_pair (triangle_overAB_cartesian T),T.overAB_range]

#print axioms Diagram.overAB_snd
#print axioms Diagram.triple_overAB
#print axioms Diagram.triple_overAD
#print axioms Diagram.triple_overBD
#print axioms Diagram.overTriple_open
#print axioms Diagram.overTriple_range
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
