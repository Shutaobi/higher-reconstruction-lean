import HigherReconstruction.DiagonalBRTVDrinfeldWordJetLinear31

/-! A lower triangular jet in degree p has a diagonal of degree p
and a lower entry of degree p+1. Its differential is (f,g)↦(g,0). -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
open ExactDrinfeldFreeModel31 (LiteralWordLinear31)
open DiagonalWeights (twist)
open DiagonalTower (Cochain Chain)
universe u w
variable {k : Type u} [Field k]

abbrev JetHom31 (U V : ℤ → LiteralWordLinear31 k) (p : ℤ) :=
  JetGraded31 U V p × JetGraded31 U V (p+1)

def jetHomComplex31 (U V : ℤ → LiteralWordLinear31 k) : Cochain.{u,u+1} k where
  X := JetHom31 U V
  d p := {
    toFun x := (x.2,0)
    map_add' _x _y := Prod.ext rfl (zero_add (0 : JetGraded31 U V (p+1+1))).symm
    map_smul' a _x := Prod.ext rfl (smul_zero a).symm }
  dd _ _ := rfl

variable {U V W : ℤ → LiteralWordLinear31 k}

def jetHomId31 (U : ℤ → LiteralWordLinear31 k) : JetHom31 U U 0 :=
  (jetGradId31 U,0)

def jetHomCompCore31 {p q n : ℤ} (e : p+q=n)
    (f : JetHom31 V W p) (g : JetHom31 U V q) : JetHom31 U W n :=
  (jetGradComp31 e f.1 g.1,
    jetGradComp31 (show p+1+q=n+1 by omega) f.2 g.1 +
      twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 g.2))

theorem jetGradComp_smulLeft31 {p q n : ℤ} (e : p+q=n) (a : k)
    (f : JetGraded31 V W p) (g : JetGraded31 U V q) :
    jetGradComp31 e (a • f) g = a • jetGradComp31 e f g :=
  congrArg (fun h : JetGraded31 U V q →ₗ[k] JetGraded31 U W n => h g)
     (map_smul (jetGradCompLin31 e) a f)

theorem jetGradComp_smulRight31 {p q n : ℤ} (e : p+q=n) (a : k)
    (f : JetGraded31 V W p) (g : JetGraded31 U V q) :
    jetGradComp31 e f (a • g) = a • jetGradComp31 e f g :=
  map_smul (jetGradCompLin31 e f) a g

theorem jetTwistSum31 {M : Type*} [AddCommGroup M] (p : ℤ) (x y : M) :
    twist p (x+y) = twist p x + twist p y := by
  unfold twist
  split
  · rfl
  · abel

def jetHomComp31 {p q n : ℤ} (e : p+q=n) :
    JetHom31 V W p →ₗ[k] JetHom31 U V q →ₗ[k] JetHom31 U W n where
  toFun f := {
    toFun := jetHomCompCore31 e f
    map_add' g h := by
      apply Prod.ext
      · exact jetGradComp_addRight31 e f.1 g.1 h.1
      · change jetGradComp31 (show p+1+q=n+1 by omega) f.2 (g.1+h.1) +
          twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 (g.2+h.2)) =
          (jetGradComp31 (show p+1+q=n+1 by omega) f.2 g.1 +
            twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 g.2)) +
          (jetGradComp31 (show p+1+q=n+1 by omega) f.2 h.1 +
            twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 h.2))
        rw [jetGradComp_addRight31,jetGradComp_addRight31,jetTwistSum31]
        abel
    map_smul' a g := by
      apply Prod.ext
      · exact jetGradComp_smulRight31 e a f.1 g.1
      · change jetGradComp31 (show p+1+q=n+1 by omega) f.2 (a • g.1) +
          twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 (a • g.2)) =
          a • (jetGradComp31 (show p+1+q=n+1 by omega) f.2 g.1 +
            twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 g.2))
        rw [jetGradComp_smulRight31,jetGradComp_smulRight31]
        by_cases hp : p%2=0
        · simp only [twist,if_pos hp,smul_add]
        · simp only [twist,if_neg hp,smul_add,smul_neg] }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply Prod.ext
    · exact jetGradComp_addLeft31 e f.1 g.1 h.1
    · change jetGradComp31 (show p+1+q=n+1 by omega) (f.2+g.2) h.1 +
        twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) (f.1+g.1) h.2) =
        (jetGradComp31 (show p+1+q=n+1 by omega) f.2 h.1 +
          twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 h.2)) +
        (jetGradComp31 (show p+1+q=n+1 by omega) g.2 h.1 +
          twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) g.1 h.2))
      rw [jetGradComp_addLeft31,jetGradComp_addLeft31,jetTwistSum31]
      abel
  map_smul' a f := by
    apply LinearMap.ext
    intro g
    apply Prod.ext
    · exact jetGradComp_smulLeft31 e a f.1 g.1
    · change jetGradComp31 (show p+1+q=n+1 by omega) (a • f.2) g.1 +
        twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) (a • f.1) g.2) =
        a • (jetGradComp31 (show p+1+q=n+1 by omega) f.2 g.1 +
          twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 g.2))
      rw [jetGradComp_smulLeft31,jetGradComp_smulLeft31]
      by_cases hp : p%2=0
      · simp only [twist,if_pos hp,smul_add]
      · simp only [twist,if_neg hp,smul_add,smul_neg]

#print axioms jetHomComplex31
#print axioms jetHomId31
#print axioms jetHomCompCore31
#print axioms jetGradComp_smulLeft31
#print axioms jetGradComp_smulRight31
#print axioms jetHomComp31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
end
