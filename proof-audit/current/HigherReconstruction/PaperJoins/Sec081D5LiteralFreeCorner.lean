import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import HigherReconstruction.D5GeoCompletedChartMcKay

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct

universe u
variable {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2500000

/-- The actual origin of the Cartan, not the c=0 arc. -/
local instance cartanZeroPath22 : Algebra (Cartan K) K :=
  (MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)).toAlgebra

variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)

private def middleC22 : Γ := T.X .u₂ * T.X .v₂
private def middleD22 : Γ :=
  (T.X .u₂ * (T.X .plus * T.X .qplus - T.X .minus * T.X .qminus)) * T.X .v₂

/-- Original free-to-free *numerators*: UCDZ, UCZ, UDZ for x,y,z. -/
def freeNumerator22 (j : Coord) : Γ :=
  (T.U * (match j with
    | .x => middleC22 T * middleD22 T
    | .y => middleC22 T
    | .z => middleD22 T)) * T.Z

theorem freeNumerator22_fixed (j : Coord) :
    T.E none * freeNumerator22 T j * T.E none = freeNumerator22 T j := by
  unfold freeNumerator22
  generalize (match j with
    | .x => middleC22 T * middleD22 T
    | .y => middleC22 T
    | .z => middleD22 T) = m
  calc
    T.E none * (T.U * m * T.Z) * T.E none =
        (T.E none * T.U) * m * (T.Z * T.E none) := by simp only [mul_assoc]
    _ = _ := by rw [T.sourceU, T.targetZ]

/-- The central *algebraic* fibre. This corner survives the Cartan-origin
base change; it is deliberately taken before deleting the extending vertex. -/
abbrev originFreeCorner22 : Submodule K (K ⊗[Cartan K] Γ) :=
  Time.fixed (R:=K) ((1 : K) ⊗ₜ[Cartan K] T.E none) ((1 : K) ⊗ₜ[Cartan K] T.E none)

def originFreePath22 (j : Coord) : ↥(originFreeCorner22 T) := by
  refine ⟨(1 : K) ⊗ₜ[Cartan K] freeNumerator22 T j, ?_⟩
  apply (Time.mem_fixed (R:=K) _ _ _).2
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, freeNumerator22_fixed T j]

private def originScale22 (iota : K) : Coord → K
  | .x => (16 * iota)⁻¹
  | .y => (4 : K)⁻¹
  | .z => -(8 : K)⁻¹

def originNormPath22 (iota : K) (j : Coord) : ↥(originFreeCorner22 T) :=
  originScale22 iota j • originFreePath22 T j

/-- Reuse the source paths also in the concrete completed central algebra;
this membership does not assume polynomial generation *after* completion. -/
def completedFreeNumerator22 [Algebra (Ambient K) Γ] (j : Coord) :
    letI := centralAlg K
    ↥(Time.fixed (R:=centralRing K)
      ((1 : centralRing K) ⊗ₜ[Ambient K] T.E none)
      ((1 : centralRing K) ⊗ₜ[Ambient K] T.E none)) := by
  letI := centralAlg K
  refine ⟨(1 : centralRing K) ⊗ₜ[Ambient K] freeNumerator22 T j, ?_⟩
  apply (Time.mem_fixed (R:=centralRing K) _ _ _).2
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, freeNumerator22_fixed T j]

/-- The actual polynomial D5 presentation at b=0, not the full formal
power-series ring treated as a finitely generated algebra. -/
def d5AlgebraicIdeal22 (K : Type u) [Field K] : Ideal (MvPolynomial Coord K) :=
  Ideal.span {MvPolynomial.X Coord.x ^ 2 +
    MvPolynomial.X Coord.y * MvPolynomial.X Coord.z ^ 2 + MvPolynomial.X Coord.y ^ 4}

abbrev d5Algebraic22 (K : Type u) [Field K] := MvPolynomial Coord K ⧸ d5AlgebraicIdeal22 K
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.FreeMesh22
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

-- Only ring axioms, no commutative normalization of noncommutative words.
local macro "words22" : tactic => `(tactic|
  (simp only [pow_succ, pow_zero, one_mul, mul_one, add_mul, mul_add,
    sub_mul, mul_sub, neg_mul, mul_neg, zero_mul, mul_zero, mul_assoc] <;> abel))

section Ring
variable {A : Type u} [Ring A]

private theorem squareVia22 (p q : A) (h : q*p = 0) : (p*q)*(p*q) = 0 := by
  calc _ = p*(q*p)*q := by words22
       _ = 0 := by rw [h,mul_zero,zero_mul]

private theorem fork22 (x y p q : A) (sum : y*x=p+q) (pp : p*p=0) (qq : q*q=0) :
    let C := x*y; let D := x*(p-q)*y
    C*D = -(D*C) ∧ D*D = C^4 := by
  dsimp only
  have es : (p-q)*(y*x) = -((y*x)*(p-q)) := by
    rw [sum]; simp only [sub_mul,mul_add,add_mul,mul_sub,pp,qq]; abel
  have ee : (p-q)*(p-q) = -((y*x)*(y*x)) := by
    rw [sum]; simp only [sub_mul,mul_add,add_mul,mul_sub,pp,qq]; abel
  constructor
  · calc
      _ = x*((y*x)*(p-q))*y := by words22
      _ = x*(-((p-q)*(y*x)))*y := by rw [es,neg_neg]
      _ = _ := by words22
  · calc
      _ = x*((p-q)*(y*x))*(p-q)*y := by words22
      _ = -(x*(y*x)*((p-q)*(p-q))*y) := by rw [es]; words22
      _ = _ := by rw [ee]; words22

private theorem through22 (a u h : A) (e : a*u=u*h) (n : ℕ) : a^n*u=u*h^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = a^n*(a*u) := by rw [pow_succ,mul_assoc]
      _ = (a^n*u)*h := by rw [e,mul_assoc]
      _ = _ := by rw [ih,pow_succ,mul_assoc]

/-- Abstract bivalent calculation after the true adjacent meshes are used.
No centrality, faithful matrix representation, or identification of a center. -/
private theorem bivalent22 (u z p q c d : A)
    (p0 : p=z*u) (uz : u*z=0) (qq : q*q=0) (c0 : c=p+q)
    (cd : c*d=-(d*c)) (dd : d*d=c^4) :
    let a := u*c*z; let b := u*d*z; let l := u*(c*d)*z
    a*b=b*a ∧ a*l=l*a ∧ b*l=l*b ∧ l^2=a^4+a*b^2 := by
  let a := u*c*z
  let b := u*d*z
  let l := u*(c*d)*z
  change a*b=b*a ∧ a*l=l*a ∧ b*l=l*b ∧ l^2=a^4+a*b^2
  have up : u*p=0 := by rw [p0,← mul_assoc,uz,zero_mul]
  have pz : p*z=0 := by rw [p0,mul_assoc,uz,mul_zero]
  have pp : p*p=0 := by rw [p0]; exact squareVia22 z u uz
  have cp : c^2=c*p+p*c := by
    rw [c0,pow_two]; simp only [add_mul,mul_add,pp,qq]; abel
  have pc : p*c=c^2-c*p := by rw [cp]; abel
  have dc : d*c=-(c*d) := by rw [cd,neg_neg]
  have dc2 : d*c^2=c^2*d := by
    calc _ = (d*c)*c := by words22
         _ = (-(c*d))*c := congrArg (fun v : A => v*c) dc
         _ = -(c*(d*c)) := by words22
         _ = _ := by rw [dc]; words22
  have au : a*u=u*c^2 := by
    calc _ = u*(c*p) := by dsimp [a]; rw [p0]; words22
         _ = u*(c*p)+u*(p*c) := by rw [←mul_assoc u p c,up,zero_mul,add_zero]
         _ = _ := by rw [cp,mul_add]
  have za : z*a=c^2*z := by
    calc _ = (p*c)*z := by dsimp [a]; rw [p0]; words22
         _ = (c*p)*z+(p*c)*z := by rw [mul_assoc c p z,pz,mul_zero,zero_add]
         _ = _ := by rw [cp,add_mul]
  have abComm (w : A) (wc : w*c^2=c^2*w) : a*(u*w*z)=(u*w*z)*a := by
    calc _ = (a*u)*w*z := by words22
         _ = u*(c^2*w)*z := by rw [au]; words22
         _ = u*w*(z*a) := by rw [←wc,za]; words22
         _ = _ := by words22
  have cdc : (c*d)*c^2=c^2*(c*d) := by
    calc _ = c*(d*c^2) := by rw [mul_assoc]
         _ = _ := by rw [dc2]; words22
  refine ⟨abComm d dc2,abComm (c*d) cdc,?_,?_⟩
  · apply sub_eq_zero.mp
    calc
      b*l-l*b = (u*d)*(p*c)*d*z-(u*(c*d))*p*d*z := by dsimp [l,b]; rw [p0]; words22
      _ = (u*d)*(p*c+c*p)*d*z := by rw [cd]; words22
      _ = (u*d)*c^2*d*z := by rw [add_comm (p*c) (c*p),←cp]
      _ = u*c^2*(d*d)*z := by
        calc _ = u*(d*c^2)*d*z := by simp only [mul_assoc]
             _ = _ := by rw [dc2]; simp only [mul_assoc]
      _ = (u*(c^2)^3)*z := by rw [dd]; words22
      _ = (a^3*u)*z := by rw [through22 a u (c^2) au 3]
      _ = 0 := by rw [mul_assoc,uz,mul_zero]
  · have a4 : a^4=u*c^7*z := by
      calc _ = a^3*a := by rw [pow_succ]
           _ = (a^3*u)*c*z := by dsimp [a]; simp only [mul_assoc]
           _ = _ := by rw [through22 a u (c^2) au 3]; words22
    have ab2 : a*b^2=u*c^2*d*p*d*z := by
      calc _ = (a*u)*d*p*d*z := by dsimp [b]; rw [p0]; words22
           _ = _ := by rw [au]
    calc
      l^2 = (u*(c*d))*(p*c)*d*z := by dsimp [l]; rw [p0]; words22
      _ = (u*c)*(d*c^2)*d*z-(u*c)*(d*c)*p*d*z := by rw [pc]; words22
      _ = u*c^7*z + u*c^2*d*p*d*z := by
        rw [dc2,dc]
        calc _ = u*c^3*(d*d)*z+u*c^2*d*p*d*z := by words22
             _ = _ := by rw [dd]; words22
      _ = _ := by rw [a4,ab2]

/-- The source's ten arrows and exactly its six Cartan-origin mesh relations. -/
theorem sixMeshes22 (u z i j x y p q r s : A)
    (extra : u*z=0) (first : i*j=0) (second : x*y-j*i-z*u=0)
    (fork : p*q+r*s-y*x=0) (pos : q*p=0) (neg : s*r=0) :
    let c := x*y; let d := x*(p*q-r*s)*y
    let a := u*c*z; let b := u*d*z; let l := u*(c*d)*z
    a*b=b*a ∧ a*l=l*a ∧ b*l=l*b ∧ l^2=a^4+a*b^2 := by
  have e₁ := sub_eq_zero.mp second
  have c₀ : x*y=z*u+j*i := sub_eq_iff_eq_add.mp e₁
  have f₀ : y*x=p*q+r*s := (sub_eq_zero.mp fork).symm
  obtain ⟨cd,dd⟩ := fork22 x y (p*q) (r*s) f₀ (squareVia22 p q pos) (squareVia22 r s neg)
  exact bivalent22 u z (z*u) (j*i) (x*y) (x*(p*q-r*s)*y) rfl extra
    (squareVia22 j i first) c₀ cd dd
end Ring

section Native
variable {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
local instance originalOrigin22 : Algebra (Cartan K) K :=
  (MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)).toAlgebra
variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)

/-- All relations in this theorem are obtained from the SAME T before
quotienting by the extending vertex. No Universal or external isomorphism. -/
theorem originalMeshWords22 :
    let a := (originFreePath22 T .y).val
    let b := (originFreePath22 T .z).val
    let l := (originFreePath22 T .x).val
    a*b=b*a ∧ a*l=l*a ∧ b*l=l*b ∧ l^2=a^4+a*b^2 := by
  let f : Γ →ₐ[Cartan K] K ⊗[Cartan K] Γ := Algebra.TensorProduct.includeRight
  let v : Cartan K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)
  have kill (b : Cartan K) (hb : v b=0) (t : Γ) : f (b • t) = 0 := by
    rw [map_smul, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
    change (v b ⊗ₜ[Cartan K] (1:Γ)) * f t = 0
    rw [hb,TensorProduct.zero_tmul,zero_mul]
  let c := f (T.X .u₂)*f (T.X .v₂)
  let d := f (T.X .u₂)*(f (T.X .plus)*f (T.X .qplus)-
    f (T.X .minus)*f (T.X .qminus))*f (T.X .v₂)
  have hy : (originFreePath22 T .y).val = f T.U * c * f T.Z := by
    change f (T.U*(T.X .u₂*T.X .v₂)*T.Z) = _
    dsimp only [c]; simp only [map_mul]
  have hz : (originFreePath22 T .z).val = f T.U * d * f T.Z := by
    change f (T.U*(T.X .u₂*(T.X .plus*T.X .qplus-T.X .minus*T.X .qminus)*T.X .v₂)*T.Z) = _
    dsimp only [d]; simp only [map_mul,map_sub]
  have hx : (originFreePath22 T .x).val = f T.U * (c*d) * f T.Z := by
    change f (T.U*((T.X .u₂*T.X .v₂)*(T.X .u₂*(T.X .plus*T.X .qplus-
      T.X .minus*T.X .qminus)*T.X .v₂))*T.Z) = _
    dsimp only [c,d]; simp only [map_mul,map_sub]
  dsimp only
  rw [hy,hz,hx]
  apply sixMeshes22 (f T.U) (f T.Z) (f (T.X .u₁)) (f (T.X .v₁)) (f (T.X .u₂))
    (f (T.X .v₂)) (f (T.X .plus)) (f (T.X .qplus)) (f (T.X .minus)) (f (T.X .qminus))
  · simpa only [map_mul] using (congrArg (fun t => f t) T.extra).trans (kill _ (by simp [v]) _)
  · simpa only [map_mul] using (congrArg (fun t => f t) T.first).trans (kill _ (by simp [v]) _)
  · simpa only [map_sub,map_mul] using (congrArg (fun t => f t) T.second).trans (kill _ (by simp [v]) _)
  · simpa only [map_add,map_sub,map_mul] using (congrArg (fun t => f t) T.fork).trans (kill _ (by simp [v]) _)
  · simpa only [map_mul] using (congrArg (fun t => f t) T.pos).trans (kill _ (by simp [v]) _)
  · simpa only [map_mul] using (congrArg (fun t => f t) T.neg).trans (kill _ (by simp [v]) _)

-- There is no new choice of target coordinates in this algebraic step.
private def scale22 (ii : K) : Coord → K
  | .x => (16*ii)⁻¹ | .y => 4⁻¹ | .z => -8⁻¹

/-- The displayed primary polynomial itself, before completion or any choice
of disk c. In particular this is NOT a claim about H_(c=0) as a family. -/
theorem actualH022 {A : Type u} [CommRing A] (x y z : A) :
    familyH (0 : Weyl.Vec A) x y z = x^2+y*z^2+y^4 := by
  classical
  simp [familyH,familyG,familyF,orbitProduct,Polynomial.divX_X_pow]

private theorem scaleRelation22 [CharZero K] (ii : K) (hii : ii^2 = -1)
    {H : Type u} [CommRing H] [Algebra K H] (a b l : H) (eq : l^2=a^4+a*b^2) :
    (algebraMap K H (scale22 ii .x)*l)^2 +
    (algebraMap K H (scale22 ii .y)*a)*(algebraMap K H (scale22 ii .z)*b)^2 +
    (algebraMap K H (scale22 ii .y)*a)^4 = 0 := by
  have co1 : (scale22 ii .x)^2 = -((scale22 ii .y)^4) := by
    change ((16*ii)⁻¹)^2 = -(((4:K)⁻¹)^4)
    calc _ = ((16*ii)^2)⁻¹ := inv_pow _ _
         _ = _ := by rw [mul_pow,hii]; norm_num
  have co2 : (scale22 ii .y)*(scale22 ii .z)^2 = (scale22 ii .y)^4 := by
    dsimp [scale22]; norm_num
  have h1 := congrArg (algebraMap K H) co1
  have h2 := congrArg (algebraMap K H) co2
  simp only [map_pow,map_neg] at h1
  simp only [map_mul,map_pow] at h2
  calc
    _ = (algebraMap K H (scale22 ii .x))^2*l^2 +
        ((algebraMap K H (scale22 ii .y))*(algebraMap K H (scale22 ii .z))^2)*(a*b^2) +
        (algebraMap K H (scale22 ii .y))^4*a^4 := by ring
    _ = 0 := by rw [h1,h2,eq]; ring

/-- Unital K-algebra map into the ORIGINAL corner, expressed using its
already installed K-submodule: unit maps to e (NOT to ambient 1), all
products and all three generator values are certified. Not a surjectivity,
injectivity, comparison with geometric coordinate action, or family theorem. -/
theorem literalOriginalQuotient22 [CharZero K] (ii : K) (hii : ii^2 = -1) :
    ∃ q : d5Algebraic22 K →ₗ[K] ↥(originFreeCorner22 T),
      (q 1).val = (1:K) ⊗ₜ[Cartan K] T.E none ∧
      (∀ f g, (q (f*g)).val=(q f).val*(q g).val) ∧
      (∀ j : Coord, q (Ideal.Quotient.mk (d5AlgebraicIdeal22 K) (MvPolynomial.X j)) =
        originNormPath22 T ii j) := by
  classical
  let e := (1:K) ⊗ₜ[Cartan K] T.E none
  let w : Coord → K ⊗[Cartan K] Γ := fun j => (originFreePath22 T j).val
  have ee : e*e=e := by
    let f : Γ →ₐ[Cartan K] K ⊗[Cartan K] Γ := Algebra.TensorProduct.includeRight
    have ep : T.E none * T.E none = T.E none := by
      simpa only [if_pos rfl] using T.ortho none none
    exact (map_mul f (T.E none) (T.E none)).symm.trans (congrArg (fun x : Γ => f x) ep)
  have supp (j) : e*w j*e=w j := (Time.mem_fixed (R:=K) _ _ _).1 (originFreePath22 T j).property
  have left (j) : e*w j=w j := calc
    _ = e*(e*w j*e) := congrArg (fun v => e*v) (supp j).symm
    _ = (e*e)*w j*e := by words22
    _ = _ := by rw [ee,supp]
  have right (j) : w j*e=w j := calc
    _ = (e*w j*e)*e := congrArg (fun v => v*e) (supp j).symm
    _ = e*w j*(e*e) := by words22
    _ = _ := by rw [ee,supp]
  obtain ⟨ab,al,bl,eq⟩ := originalMeshWords22 T
  let H := Algebra.adjoin K (Set.range w)
  letI : CommRing H := Algebra.adjoinCommRingOfComm K (s:=Set.range w) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    cases i <;> cases j <;> (first | rfl | exact ab | exact ab.symm | exact al | exact al.symm | exact bl | exact bl.symm))
  let gen (j : Coord) : H := ⟨w j,Algebra.subset_adjoin (Set.mem_range_self j)⟩
  have rel : (gen .x)^2=(gen .y)^4+(gen .y)*(gen .z)^2 := Subtype.ext eq
  let ev : MvPolynomial Coord K →ₐ[K] H :=
    MvPolynomial.aeval (fun j => algebraMap K H (scale22 ii j)*gen j)
  have ker : d5AlgebraicIdeal22 K ≤ RingHom.ker ev.toRingHom := by
    apply Ideal.span_le.mpr
    rintro u (rfl : u = _)
    change ev _ = 0
    simp only [map_add,map_mul,map_pow]
    simpa [ev] using scaleRelation22 ii hii (gen .y) (gen .z) (gen .x) rel
  let F : d5Algebraic22 K →ₐ[K] H := Ideal.Quotient.liftₐ _ ev (fun f hf => ker hf)
  have ecomm (t : H) : Commute e t.val :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute t.property (by
      rintro _ ⟨j,rfl⟩; exact (left j).trans (right j).symm)
  let corner : H →ₗ[K] ↥(originFreeCorner22 T) :=
    { toFun := fun t => ⟨e*t.val,(Time.mem_fixed (R:=K) _ _ _).2 (by
        change e*(e*t.val)*e=e*t.val
        calc _ = (e*e)*(t.val*e) := by words22
             _ = e*(e*t.val) := by rw [ee,(ecomm t).eq]
             _ = _ := by rw [←mul_assoc,ee])⟩
      map_add' := fun x y => Subtype.ext (mul_add e x.val y.val)
      map_smul' := fun r x => Subtype.ext (mul_smul_comm (r : K) e (x.val : K ⊗[Cartan K] Γ)) }
  refine ⟨corner.comp F.toLinearMap, ?_, ?_, ?_⟩
  · change e*(F 1).val=e
    rw [map_one]; exact mul_one e
  · intro f g
    change e*(F (f*g)).val = (e*(F f).val)*(e*(F g).val)
    rw [map_mul]
    change e*((F f).val*(F g).val) = (e*(F f).val)*(e*(F g).val)
    calc _ = (e*e)*(F f).val*(F g).val := by rw [ee,mul_assoc]
         _ = e*(e*(F f).val)*(F g).val := by words22
         _ = e*((F f).val*e)*(F g).val :=
           congrArg (fun v => e*v*(F g).val) (ecomm (F f)).eq
         _ = _ := by words22
  · intro j
    apply Subtype.ext
    change e*(F (Ideal.Quotient.mk (d5AlgebraicIdeal22 K) (MvPolynomial.X j))).val =
      (originNormPath22 T ii j).val
    have valj : F (Ideal.Quotient.mk (d5AlgebraicIdeal22 K) (MvPolynomial.X j)) =
        algebraMap K H (scale22 ii j)*gen j := by
      change ev (MvPolynomial.X j) = _
      simp [ev]
    rw [valj]
    change e*((algebraMap K (K ⊗[Cartan K] Γ) (scale22 ii j))*w j) = _
    rw [←Algebra.smul_def, mul_smul_comm, left]
    cases j <;> rfl

#print axioms sixMeshes22
#print axioms originalMeshWords22
#print axioms actualH022
#print axioms literalOriginalQuotient22
end Native
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.FreeMesh22
end
