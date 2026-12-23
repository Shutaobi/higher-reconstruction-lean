import HigherReconstruction.PaperJoins.Sec031PhysicalCF9OnTruePointedPositiveNorm
import HigherReconstruction.PaperJoins.Sec031CFOriginalPostOrderedFaceSubstitution

/-! Terminal for CF A.5 in the actual chosen coefficient palette. The counital
extension has U(1)=1, not an infinite sum of powers of the multiplication.
Only the *reader* sends the vacuum to multiplication. Neither native Seven nor
the projection of either composite QD U or U QT is an input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open PolyComparison.Flow PolyComparison Grid Grid.Sym Grid.Sym.Power
open scoped Classical TensorProduct DirectSum
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {S T : Type} [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
variable {K : Type} [Field K] [LinearOrder K]
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000

private def positiveKeys31 (xs : List (Weight.Key I)) : Prop :=
  ∀ t ∈ xs, 0 ≤ t.r

omit [Fintype I] [DecidableEq I] in
private theorem positiveSplit31 {n : ℕ} (X : Fin n → Weight.Key I) (hx : ∀ i, 0 ≤ (X i).r)
    (π : Equiv.Perm (Fin n)) (c : ℕ) :
    positiveKeys31 ((List.ofFn (X ∘ π)).take c) ∧
    positiveKeys31 ((List.ofFn (X ∘ π)).drop c) := by
  let xs := List.ofFn (X ∘ π)
  have h : ∀ t ∈ xs, 0 ≤ t.r := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hx (π i)
  have both (t) (ht : t ∈ xs.take c ∨ t ∈ xs.drop c) : 0 ≤ t.r := by
    apply h t
    rw [← List.take_append_drop c xs]
    exact List.mem_append.mpr ht
  exact ⟨fun t ht => both t (Or.inl ht), fun t ht => both t (Or.inr ht)⟩

/-- The CATTANEO-FELDER coproduct, independently of any law or graph mass.
The cut is on the unnormalized symmetric word, so both empty cuts occur. -/
def cf9NormCut31 {n : ℕ} (N : List (Weight.Key I) → S) (X : Fin n → Weight.Key I) :
    S ⊗[k] S :=
  ∑ c : Split n, Grid.Sym.orientation k X c.val.2 •
    (N ((List.ofFn (X ∘ c.val.2)).take c.val.1.val) ⊗ₜ[k]
     N ((List.ofFn (X ∘ c.val.2)).drop c.val.1.val))

/-- The source coderivation alone, using the true bilateral Schouten coefficient,
not the target bracket or any Taylor table. -/
def cf9NormSourceQ31 {n : ℕ} (o : Weight.Labels I) (N : List (Weight.Key I) → S)
    (X : Fin n → Weight.Key I) : S :=
  ∑ p : Ordered n, Weight.χ k (Stokes.exponent X p) •
    (∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) (X p.val.1) (X p.val.2),
      Grid.CFSource.B o k (X p.val.1) (X p.val.2) t • N (t :: Grid.sublist X (mark p)ᶜ))

/-- Individual generators/operations of the actual *polynomial* cofree host.
For its intended instance S=C(Tpoly[1]), T=C(Dpoly[1]) with the formal
rank-zero generators adjoined. norm implements iota N on polynomial words;
an arbitrary value off this domain is immaterial. read is epsilon*mu+pi_1,
with coefficients read in P. two on homogeneous tensors is one-half the
ordinary graded Hochschild Q₂ in those same coordinates. -/
structure CF9CofreeCoordinates31 (k I S T : Type) [Field k] [CharZero k] [Fintype I]
    [DecidableEq I] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    (o : Weight.Labels I) (P : Palette k I) where
  unitS : S
  unitT : T
  norm : List (Weight.Key I) → S
  U : S →ₗ[k] T
  QT : S →ₗ[k] S
  QD : T →ₗ[k] T
  deltaS : S →ₗ[k] S ⊗[k] S
  deltaT : T →ₗ[k] T ⊗[k] T
  read : T →ₗ[k] Arrays P
  two : (T ⊗[k] T) →ₗ[k] Arrays P
  level : ℤ → T → Prop
  vacuum : norm [] = unitS
  counit : U unitS = unitT
  read_unit : ∀ w : List (E P), (∀ t ∈ w, 0 ≤ t.2) → read unitT w = Unsuspend.μ P w
  graded : ∀ js, (∀ t ∈ js, 0 ≤ t.r) → level (Grid.index js) (U (norm js))
  norm_cut : ∀ {n : ℕ} (X : Fin n → Weight.Key I), (∀ i, 0 ≤ (X i).r) →
    deltaS (norm (List.ofFn X)) = cf9NormCut31 (k:=k) norm X
  norm_Q : ∀ {n : ℕ} (X : Fin n → Weight.Key I), (∀ i, 0 ≤ (X i).r) →
    QT (norm (List.ofFn X)) = cf9NormSourceQ31 (k:=k) o norm X
  coalgebra : deltaT.comp U = (TensorProduct.map U U).comp deltaS
  target_Q : ∀ a (w : List (E P)), (∀ t ∈ w, 0 ≤ t.2) →
    read (QD a) w = two (deltaT a) w
  binary : ∀ p q a b, level p a → level q b → ∀ w : List (E P),
    (∀ t ∈ w, 0 ≤ t.2) →
    two (a ⊗ₜ[k] b) w =
      (2:k)⁻¹ • Unsuspend.Q₂ (Unsuspend.susp P) p q (read a) (read b) w

namespace CF9CofreeCoordinates31
variable {o : Weight.Labels I} {P : Palette k I}
variable (D : CF9CofreeCoordinates31 k I S T o P)

private def row31 (js : List (Weight.Key I)) : Arrays P := D.read (D.U (D.norm js))

/-- Actual contraction of the primitive target bracket with the coalgebra
identity; it is not an assumed equality on the composite QD U. -/
private theorem target31 {n : ℕ} (X : Fin n → Weight.Key I) (hx : ∀ i, 0 ≤ (X i).r)
    (w : List (E P)) (hw : ∀ t ∈ w, 0 ≤ t.2) :
    D.read (D.QD (D.U (D.norm (List.ofFn X)))) w =
      Unsuspend.post D.row31 X w := by
  classical
  let ev := (LinearMap.proj w : Arrays P →ₗ[k] Letters k (E P))
  rw [D.target_Q (D.U (D.norm (List.ofFn X))) w hw]
  change ev (D.two (D.deltaT (D.U (D.norm (List.ofFn X))))) = ev (Unsuspend.post D.row31 X)
  have cut : D.deltaT (D.U (D.norm (List.ofFn X))) =
      (TensorProduct.map D.U D.U) (D.deltaS (D.norm (List.ofFn X))) :=
    LinearMap.congr_fun D.coalgebra (D.norm (List.ofFn X))
  rw [cut, D.norm_cut X hx]
  simp only [cf9NormCut31, Unsuspend.post, Grid.Sym.orderedFaces, map_sum, map_smul,
    TensorProduct.map_tmul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let xs := List.ofFn (X ∘ c.val.2)
  let a := xs.take c.val.1.val
  let b := xs.drop c.val.1.val
  have h := positiveSplit31 X hx c.val.2 c.val.1.val
  change Grid.Sym.orientation k X c.val.2 • D.two (D.U (D.norm a) ⊗ₜ[k] D.U (D.norm b)) w =
    (2:k)⁻¹ • (Grid.Sym.orientation k X c.val.2 •
      Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index a) (Grid.index b) (D.row31 a) (D.row31 b) w)
  rw [D.binary _ _ _ _ (D.graded a h.1) (D.graded b h.2) w hw]
  exact smul_comm (Grid.Sym.orientation k X c.val.2) ((2:k)⁻¹)
    (Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index a) (Grid.index b) (D.row31 a) (D.row31 b) w)

/-- QT before any Taylor map; source_Q is transported through TWO linear
maps. No target shuffle facts and no use of the Q-morphism here. -/
private theorem source31 {n : ℕ} (X : Fin n → Weight.Key I) (hx : ∀ i, 0 ≤ (X i).r) :
    D.read (D.U (D.QT (D.norm (List.ofFn X)))) =
      Unsuspend.pre D.row31 (Grid.CFSource.B o k) X := by
  rw [D.norm_Q X hx]
  simp only [cf9NormSourceQ31, Unsuspend.pre, row31, map_sum, map_smul]

/-- Only the one-linear Taylor coefficient of the *specified* CF(9) is
compared across representations. The RHS is the installed corestriction
on the actual direct-sum injection; no Q, cuts or binary operations occur. -/
def LiteralCorestriction31 (mass : (b m : ℕ) → Top b m → k) : Prop :=
  ∀ (a : Weight.Key I) (l : List (Weight.Key I)), (∀ t ∈ a::l, 0 ≤ t.r) →
    ∀ (w : List (E P)), (∀ t ∈ w, 0 ≤ t.2) → ∀ y : E P,
      (D.read (D.U (D.norm (a::l))) w) y =
        cf9PointedRead31 mass o P w y
          (DirectSum.lof k ℕ (fun r => Inv k I (r+1)) l.length (polarized k (a::l).get))

/-- Only scalar coefficients are compared here.  The installed reader has
K : Type (not Type u); in particular the intended K=ℝ is admitted. -/
private theorem agreeCoefficient31 (A : Star.Analytic K k)
    (mass : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s)
    (linear9 : D.LiteralCorestriction31 mass)
    (a : Weight.Key I) (l : List (Weight.Key I)) (hl : ∀ t ∈ a::l, 0 ≤ t.r)
    (v : List (E P)) (hv : ∀ t ∈ v, 0 ≤ t.2) (y : E P) :
    (D.read (D.U (D.norm (a::l))) v) y = (Unsuspend.component A o P (a::l) v) y := by
  let c : k := cf9PointedRead31 mass o P v y
    (DirectSum.lof k ℕ (fun r => Grid.Sym.Power.Inv k I (r+1)) l.length
      (polarized k (a::l).get))
  have h₁ : (D.read (D.U (D.norm (a::l))) v) y = c := linear9 a l hl v hv y
  have h₂ : c = (Unsuspend.component A o P (a::l) v) y :=
    cf9Pointed_original_component31 (k:=k) (I:=I) (K:=K) A mass hm o P a l v y
  exact h₁.trans h₂

private theorem agreeWord31 (A : Star.Analytic K k)
    (mass : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s)
    (linear9 : D.LiteralCorestriction31 mass) (js : List (Weight.Key I))
    (hjs : ∀ t ∈ js, 0 ≤ t.r) (v : List (E P)) (hv : ∀ t ∈ v, 0 ≤ t.2) :
    Unsuspend.component A o P js v = D.row31 js v := by
  cases js with
  | nil =>
    rw [Unsuspend.zero_component, row31, D.vacuum, D.counit]
    exact (D.read_unit v hv).symm
  | cons a l =>
    exact Finsupp.ext fun y =>
      (D.agreeCoefficient31 A mass hm linear9 a l hjs v hv y).symm

private theorem comparePost31 (A : Star.Analytic K k)
    (agree : ∀ (js : List (Weight.Key I)), (∀ t ∈ js, 0 ≤ t.r) →
      ∀ (v : List (E P)), (∀ t ∈ v, 0 ≤ t.2) → Unsuspend.component A o P js v = D.row31 js v)
    {n : ℕ} (X : Fin n → Weight.Key I) (hx : ∀ i, 0 ≤ (X i).r)
    (w : List (E P)) (hw : ∀ t ∈ w, 0 ≤ t.2) :
    Unsuspend.post (Unsuspend.component A o P) X w = Unsuspend.post D.row31 X w := by
  refine NativePolynomialPost31.original_post_inner_substitution31 A o P D.row31 X hx ?_ w hw
  intro π c v hv
  have h := positiveSplit31 X hx π c
  exact ⟨agree _ h.1 v hv, agree _ h.2 v hv⟩

private theorem comparePre31 (A : Star.Analytic K k)
    (agree : ∀ (js : List (Weight.Key I)), (∀ t ∈ js, 0 ≤ t.r) →
      ∀ (v : List (E P)), (∀ t ∈ v, 0 ≤ t.2) → Unsuspend.component A o P js v = D.row31 js v)
    {n : ℕ} (X : Fin n → Weight.Key I) (hx : ∀ i, 0 ≤ (X i).r)
    (w : List (E P)) (hw : ∀ t ∈ w, 0 ≤ t.2) :
    Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X w =
      Unsuspend.pre D.row31 (Grid.CFSource.B o k) X w := by
  let ev := (LinearMap.proj w : Arrays P →ₗ[k] Letters k (E P))
  change ev (Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X) =
    ev (Unsuspend.pre D.row31 (Grid.CFSource.B o k) X)
  simp only [Unsuspend.pre, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (fun e : Letters k (E P) => Weight.χ k (Stokes.exponent X p) • e)
  apply Finset.sum_congr rfl
  intro t ht
  apply congrArg (fun e : Letters k (E P) => Grid.CFSource.B o k (X p.val.1) (X p.val.2) t • e)
  refine agree (t::Grid.sublist X (mark p)ᶜ) ?_ w hw
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · rw [Unsuspend.source_period (k:=k) o _ _ _ ht]
    exact add_nonneg (hx _) (hx _)
  · change z ∈ (Probe.order (mark p)ᶜ).map X at hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact hx i

/-- Only here do QD and U occur together in an assumption, as the genuine
equality of CF pointed coalgebra morphisms, evaluated once on this norm. -/
private theorem atNorm31 (A : Star.Analytic K k)
    (mass : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s)
    (linear9 : D.LiteralCorestriction31 mass)
    (hCF : D.QD.comp D.U = D.U.comp D.QT)
    {n : ℕ} (X : Fin n → Weight.Key I) (hx : ∀ i, 0 ≤ (X i).r)
    (w : List (E P)) (hw : ∀ t ∈ w, 0 ≤ t.2) :
    Unsuspend.post (Unsuspend.component A o P) X w =
      Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X w := by
  have ag := D.agreeWord31 A mass hm linear9
  have q : D.QD (D.U (D.norm (List.ofFn X))) = D.U (D.QT (D.norm (List.ofFn X))) :=
    LinearMap.congr_fun hCF _
  calc
    _ = Unsuspend.post D.row31 X w := D.comparePost31 A ag X hx w hw
    _ = D.read (D.QD (D.U (D.norm (List.ofFn X)))) w := (D.target31 X hx w hw).symm
    _ = D.read (D.U (D.QT (D.norm (List.ofFn X)))) w := congrArg (fun t : T => D.read t w) q
    _ = Unsuspend.pre D.row31 (Grid.CFSource.B o k) X w := congrFun (D.source31 X hx) w
    _ = _ := (D.comparePre31 A ag X hx w hw).symm

/-- The original chart and chosen P. The same CF(9) is used on both sides. -/
theorem actualA5_of_pointed_Q31 (A : Star.Analytic K k)
    (mass : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s)
    (linear9 : D.LiteralCorestriction31 mass)
    (hCF : D.QD.comp D.U = D.U.comp D.QT) : A5 A o P := by
  apply (Unsuspend.dictionary A o P).mp
  intro n _ X hx w hw
  exact D.atNorm31 A mass hm linear9 hCF X hx w hw

#print axioms target31
#print axioms source31
#print axioms agreeCoefficient31
#print axioms comparePost31
#print axioms comparePre31
#print axioms atNorm31
#print axioms actualA5_of_pointed_Q31
end CF9CofreeCoordinates31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end