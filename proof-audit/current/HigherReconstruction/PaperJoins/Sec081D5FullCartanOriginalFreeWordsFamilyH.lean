import HigherReconstruction.PaperJoins.Sec081D5FullCartanGramSphericalFamilyH
import HigherReconstruction.PaperJoins.Sec081D5FullCartanSixTautMeshTraceReads
/-! Append after importing the two original D5 Gram / six-mesh modules.
Uses the same framed full representation throughout. No new independent
H→S, x/y/z evaluation, normalization at an arbitrary point, or choice of κ. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {S : Type u} [CommRing S]
local notation "M₂" => Matrix (Fin 2) (Fin 2) S
set_option maxRecDepth 8000
set_option maxHeartbeats 4800000

section Entries
attribute [local simp] originalTautDiagShift22 Matrix.trace_fin_two Matrix.det_fin_two
  Matrix.mul_apply Fin.sum_univ_two Matrix.vecMulVec_apply smul_eq_mul

/-- Trace of the original rank-one free composite is the original row
applied to the original matrix times its original column, also on a
nonreduced chart. This is not a surrogate character on another algebra. -/
theorem originalTautFreePathRead22 (U Z : Fin 2 → S) (M : M₂) :
    (Matrix.vecMulVec Z U*M).trace =
      U 0*(M 0 0*Z 0 + M 0 1*Z 1)+U 1*(M 1 0*Z 0+M 1 1*Z 1) := by
  rw [Matrix.trace_fin_two]
  simp
  ring

private theorem leftFreeZ22 (P Q D : M₂) (u v : S) :
    let A := originalTautDiagShift22 (P+Q) v
    let L := originalTautDiagShift22 (P-Q) u
    (L*D).trace=2*(P*D).trace-(A*D).trace+(u+v)*D.trace := by
  dsimp only
  simp
  ring

private theorem leftFreeX22 (P Q D : M₂) (u v : S) :
    let A := originalTautDiagShift22 (P+Q) v
    let L := originalTautDiagShift22 (P-Q) u
    (A*L*D).trace =
      2*((A*D).trace-A.trace*D.trace)*P.trace+2*D.trace*(P*A).trace+
      2*A.trace*(P*D).trace-2*(P*A*D).trace-A.trace*(A*D).trace+
      A.det*D.trace+(u+v)*(A*D).trace := by
  dsimp only
  simp
  ring

private theorem shiftPass22 (F N G : M₂) (w k : S) :
    originalTautDiagShift22 (F*originalTautDiagShift22 N (-w)*G) k =
      originalTautDiagShift22 (F*N*G-w • (F*G)) k := by
  ext i j
  simp
  ring

/-- CH of Cstar, applied inside the trace through the *same* free line.
Dstar is Φ(plus·qplus−minus·qminus)Ψ, retaining both signs. -/
private theorem originalPathExp22 (P Cstar Dstar A D : M₂) (t w k : S)
    (ha : A=originalTautDiagShift22 Cstar t)
    (hd : D=originalTautDiagShift22 (Dstar-w • Cstar) k) :
    (P*D).trace=(P*Dstar).trace-w*(P*Cstar).trace+k*P.trace ∧
    (P*A*D).trace=(P*Cstar*Dstar).trace+t*(P*Dstar).trace+
      (k+t*w-w*A.trace)*(P*Cstar).trace+
      (w*(A.det-t*A.trace+t^2)+t*k)*P.trace := by
  subst A
  subst D
  constructor
  · simp
    ring
  · simp
    ring
end Entries

/-- The manuscript's fixed full Cartan equation on the normalized free
line of *one* original left chart. The three raw values are the literal
UC*D*Z, UC*Z, UD*Z. Only four true line returns and the two true inner
meshes are required. We do not divide by a spectral parameter or invert
any local matrix. Half and ii are from the ground field. -/
theorem originalFullTautFreeWordFamilyH22 (b : Vec S)
    (Z U v₁ u₁ pl qp mi qm : Fin 2 → S) (F G : M₂)
    (half ii : S) (two : 2*half=1) (iiSq : ii^2= -1)
    (extra : originalTautRowCol22 U Z= -(b 0+b 1))
    (first : originalTautRowCol22 u₁ v₁=b 0-b 1)
    (pos : originalTautRowCol22 qp pl= -(b 3-b 4))
    (neg : originalTautRowCol22 qm mi= -(b 3+b 4))
    (second : F*G-Matrix.vecMulVec v₁ u₁-Matrix.vecMulVec Z U =
      (b 1-b 2) • (1 : M₂))
    (fork : Matrix.vecMulVec pl qp+Matrix.vecMulVec mi qm-G*F =
      (b 2-b 3) • (1 : M₂)) :
    let P := Matrix.vecMulVec Z U
    let Cstar := F*G
    let Dstar := F*(Matrix.vecMulVec pl qp-Matrix.vecMulVec mi qm)*G
    let ry := (P*Cstar).trace
    let rz := (P*Dstar).trace
    let rx := (P*Cstar*Dstar).trace
    let a := -(b 0+b 1)
    let Y := ry+b 0^2-a*(a+b 1-b 2)
    let Zc := -rz+b 4*ry-b 3*b 4*(a-b 2)
    let Xc := -rx-b 2*rz-b 4*(b 2+b 3)*ry+a*b 4*(Y-b 2^2)
    familyH b (ii*Xc) Y Zc=0 := by
  let P := Matrix.vecMulVec Z U
  let Q := Matrix.vecMulVec v₁ u₁
  let V := Matrix.vecMulVec pl qp
  let W := Matrix.vecMulVec mi qm
  let A := originalTautDiagShift22 (P+Q) (b 1)
  let L := originalTautDiagShift22 (P-Q) (b 0)
  let R := originalTautDiagShift22 (V-W) (-(b 4))
  let k := b 3*b 4
  let D := originalTautDiagShift22 (F*R*G) k
  let Cstar := F*G
  let Dstar := F*(V-W)*G
  let ry := (P*Cstar).trace
  let rz := (P*Dstar).trace
  let rx := (P*Cstar*Dstar).trace
  let a := -(b 0+b 1)
  let Y := -A.det
  let Zc := -rz+b 4*ry-k*(a-b 2)
  let Xc := -rx-b 2*rz-b 4*(b 2+b 3)*ry+a*b 4*(Y-b 2^2)
  obtain ⟨ta,tl,td,aa,ll,dd,al,ad,raw⟩ :=
    originalSixTautMeshTraceReads22 b Z U v₁ u₁ pl qp mi qm F G
      extra first pos neg second fork
  have zeroA : A.trace=0 := ta
  have zeroD : D.trace=0 := td
  have pair : (A*D).trace=2*(b 2*b 3*b 4) := ad
  have rawY : Y=ry+b 0^2-a*(a+b 1-b 2) := raw
  have tP : P.trace=a := calc
    _ = originalTautRowCol22 U Z := by
      rw [Matrix.trace_fin_two]
      change Z 0*U 0+Z 1*U 1=U 0*Z 0+U 1*Z 1
      ring
    _ = _ := extra
  have FG : F*G=(b 1-b 2) • (1 : M₂)+P+Q :=
    sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp second)
  have ha : A=originalTautDiagShift22 Cstar (b 2) := by
    change P+Q+b 1 • (1 : M₂) = F*G+b 2 • 1
    rw [FG,sub_smul]
    abel
  have hd : D=originalTautDiagShift22 (Dstar-b 4 • Cstar) k :=
    shiftPass22 F (V-W) G (b 4) k
  obtain ⟨pd,pad⟩ := originalPathExp22 P Cstar Dstar A D (b 2) (b 4) k ha hd
  have z0 : (L*D).trace=2*(P*D).trace-(A*D).trace+(b 0+b 1)*D.trace :=
    leftFreeZ22 P Q D (b 0) (b 1)
  have x0 : (A*L*D).trace=2*((A*D).trace-A.trace*D.trace)*P.trace+
      2*D.trace*(P*A).trace+2*A.trace*(P*D).trace-2*(P*A*D).trace-
      A.trace*(A*D).trace+A.det*D.trace+(b 0+b 1)*(A*D).trace :=
    leftFreeX22 P Q D (b 0) (b 1)
  have z2 : -(L*D).trace=2*Zc := by
    rw [z0,pd,pair,zeroD,tP]
    dsimp only [Zc,ry,rz,k,a]
    ring
  have x2 : (A*L*D).trace=2*Xc := by
    rw [x0,pad,zeroA,zeroD,pair,tP]
    dsimp only [Xc,rx,ry,rz,k,a,Y]
    ring
  have hx : half*(A*L*D).trace=Xc := calc
    _ = half*(2*Xc) := congrArg (fun x : S => half*x) x2
    _ = (2*half)*Xc := by ring
    _ = Xc := by rw [two,one_mul]
  have hz : -(half*(L*D).trace)=Zc := calc
    _ = half*(-(L*D).trace) := by ring
    _ = half*(2*Zc) := congrArg (fun z : S => half*z) z2
    _ = (2*half)*Zc := by ring
    _ = Zc := by rw [two,one_mul]
  have result := originalTautRankTwoFamilyH22 b A L D Y half ii two iiSq
    ta tl td aa ll dd al ad
  rw [hx,hz] at result
  change familyH b (ii*(-rx-b 2*rz-b 4*(b 2+b 3)*ry+
    a*b 4*((ry+b 0^2-a*(a+b 1-b 2))-b 2^2))) (ry+b 0^2-a*(a+b 1-b 2)) Zc=0
  rw [←rawY]
  exact result

#print axioms originalTautFreePathRead22
#print axioms originalFullTautFreeWordFamilyH22
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
