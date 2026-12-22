import HigherReconstruction.DiagonalBRTVDrinfeldWordJetGraded31

/-! Genuine k-bilinearity and exact integer signs for the graded jet
composition, before any comparison with the marked quotient. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
open ExactDrinfeldFreeModel31 (LiteralWordLinear31)
open DiagonalWeights (twist)
open DiagonalTower (Cochain Chain)
universe u w
variable {k : Type u} [Field k]

variable {U V W : ℤ → LiteralWordLinear31 k}

def jetGradCompLin31 {p q n : ℤ} (e : p+q=n) :
    JetGraded31 V W p →ₗ[k] JetGraded31 U V q →ₗ[k] JetGraded31 U W n where
  toFun f := {
    toFun := jetGradComp31 e f
    map_add' g h := by
      apply jetGraded_ext31
      intro i j hj x
      exact map_add (f (q+i) j ⟨by omega⟩) _ _
    map_smul' c g := by
      apply jetGraded_ext31
      intro i j hj x
      exact map_smul (f (q+i) j ⟨by omega⟩) c _ }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply jetGraded_ext31
    intro i j hj x
    rfl
  map_smul' a f := by
    apply LinearMap.ext
    intro g
    apply jetGraded_ext31
    intro i j hj x
    rfl

theorem jetGradComp_addLeft31 {p q n : ℤ} (e : p+q=n) (f f' : JetGraded31 V W p)
    (g : JetGraded31 U V q) :
    jetGradComp31 e (f+f') g = jetGradComp31 e f g + jetGradComp31 e f' g :=
  congrArg (fun h : JetGraded31 U V q →ₗ[k] JetGraded31 U W n => h g)
    (map_add (jetGradCompLin31 e) f f')

theorem jetGradComp_addRight31 {p q n : ℤ} (e : p+q=n) (f : JetGraded31 V W p)
    (g g' : JetGraded31 U V q) :
    jetGradComp31 e f (g+g') = jetGradComp31 e f g + jetGradComp31 e f g' :=
  map_add (jetGradCompLin31 e f) g g'

theorem jetGradComp_zeroLeft31 {p q n : ℤ} (e : p+q=n) (g : JetGraded31 U V q) :
    jetGradComp31 e (0 : JetGraded31 V W p) g = 0 := by
  apply jetGraded_ext31
  intro i j hj x
  rfl

theorem jetGradComp_zeroRight31 {p q n : ℤ} (e : p+q=n) (f : JetGraded31 V W p) :
    jetGradComp31 e f (0 : JetGraded31 U V q) = 0 := map_zero (jetGradCompLin31 e f)

theorem jetGradComp_twistLeft31 {p q n : ℤ} (e : p+q=n) (r : ℤ) (f : JetGraded31 V W p)
    (g : JetGraded31 U V q) :
    jetGradComp31 e (twist r f) g = twist r (jetGradComp31 e f g) :=
  by
    unfold twist
    split <;> rfl

theorem jetGradComp_twistRight31 {p q n : ℤ} (e : p+q=n) (r : ℤ) (f : JetGraded31 V W p)
    (g : JetGraded31 U V q) :
    jetGradComp31 e f (twist r g) = twist r (jetGradComp31 e f g) :=
  DiagonalWeights.twist_map (jetGradCompLin31 e f) r g

theorem jetTwistAdd31 {M : Type*} [AddCommGroup M] (p q : ℤ) (x : M) :
    twist (p+q) x = twist p (twist q x) := by
  by_cases hp : p%2=0 <;> by_cases hq : q%2=0
  · have hpq : (p+q)%2=0 := by omega
    simp [twist,hp,hq,hpq]
  · have hpq : (p+q)%2≠0 := by omega
    simp [twist,hp,hq,hpq]
  · have hpq : (p+q)%2≠0 := by omega
    simp [twist,hp,hq,hpq]
  · have hpq : (p+q)%2=0 := by omega
    simp [twist,hp,hq,hpq]

#print axioms jetGradCompLin31
#print axioms jetGradComp_addLeft31
#print axioms jetGradComp_addRight31
#print axioms jetGradComp_zeroLeft31
#print axioms jetGradComp_zeroRight31
#print axioms jetGradComp_twistLeft31
#print axioms jetGradComp_twistRight31
#print axioms jetTwistAdd31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
end
