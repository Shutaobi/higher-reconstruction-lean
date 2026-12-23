import HigherReconstruction.D5GeoCartan
import HigherReconstruction.D5GeoFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The six original D5 mesh equations in two neighbouring rank-two bundle
frames. The four end matrices are literal column-times-row products through
the four rank-one slots. No trace value, scalar marking, central equation
or geometric comparison map is a premise of the public result. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {S : Type u} [CommRing S]
set_option maxRecDepth 8000
set_option maxHeartbeats 4800000

local notation "M₂" => Matrix (Fin 2) (Fin 2) S

def originalTautDiagShift22 (M : M₂) (t : S) : M₂ := M + t • (1 : M₂)

/-- The returning arrow at the corresponding one-dimensional vertex. -/
def originalTautRowCol22 (u z : Fin 2 → S) : S := u 0*z 0+u 1*z 1

section Entries
attribute [local simp] originalTautDiagShift22 Matrix.trace_fin_two Matrix.det_fin_two
  Matrix.mul_apply Fin.sum_univ_two Matrix.vecMulVec_apply smul_eq_mul

private theorem lineTrace22 (z u : Fin 2 → S) :
    (Matrix.vecMulVec z u).trace = originalTautRowCol22 u z := by
  rw [Matrix.trace_fin_two]
  change z 0*u 0+z 1*u 1=u 0*z 0+u 1*z 1
  ring

private theorem lineDet22 (z u : Fin 2 → S) : (Matrix.vecMulVec z u).det = 0 := by
  rw [Matrix.det_fin_two]
  change (z 0*u 0)*(z 1*u 1)-(z 0*u 1)*(z 1*u 0)=0
  ring

private theorem traceSquare22 (A : M₂) : (A*A).trace = A.trace^2-2*A.det := by
  simp
  ring

private theorem shiftTr22 (P : M₂) (t : S) :
    (originalTautDiagShift22 P t).trace=P.trace+2*t := by
  simp
  ring

private theorem pencilDetSum22 (P Q : M₂) (u v : S) :
    (originalTautDiagShift22 (P-Q) u).det+(originalTautDiagShift22 (P+Q) v).det =
      2*P.det+2*Q.det+u*(P.trace-Q.trace)+v*(P.trace+Q.trace)+u^2+v^2 := by
  simp
  ring

private theorem pencilTrace22 (P Q : M₂) (u v : S) :
    (originalTautDiagShift22 (P+Q) v*originalTautDiagShift22 (P-Q) u).trace =
      P.trace^2-2*P.det-Q.trace^2+2*Q.det+
        u*(P.trace+Q.trace)+v*(P.trace-Q.trace)+2*u*v := by
  simp
  ring

private theorem pencilY22 (P Q : M₂) (t : S) :
    -(originalTautDiagShift22 (P+Q) t).det =
      (P*Q).trace-(P.trace+t)*(Q.trace+t)-P.det-Q.det := by
  simp
  ring

private theorem firstPath22 (P Q : M₂) (t : S) :
    (P*(t • (1 : M₂)+P+Q)).trace =
      (P*Q).trace+(P.trace+t)*P.trace-2*P.det := by
  simp
  ring

/-- This is 2×2 Cayley-Hamilton/cyclicity for the two different middle
vertices. The scalar rectangle can be over a nonreduced chart. -/
private theorem middleRead22 (F G R : M₂) (t k : S) (A B : M₂)
    (ha : A=originalTautDiagShift22 (F*G) t)
    (hb : B=originalTautDiagShift22 (G*F) t) :
    let D := originalTautDiagShift22 (F*R*G) k
    B.det=A.det ∧
    D.trace=(B*R).trace-t*R.trace+2*k ∧
    (A*D).trace=(B.trace-t)*(B*R).trace-B.det*R.trace+k*A.trace ∧
    D.det=(A.det-t*A.trace+t^2)*R.det+k*((B*R).trace-t*R.trace)+k^2 := by
  subst A
  subst B
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp
    ring
  · simp
    ring
  · simp
    ring
  · simp
    ring
end Entries

private theorem leafPencil22 (P Q : M₂) (u v : S)
    (hp : P.trace=-(u+v)) (hq : Q.trace=u-v) (zp : P.det=0) (zq : Q.det=0) :
    let A := originalTautDiagShift22 (P+Q) v
    let L := originalTautDiagShift22 (P-Q) u
    A.trace=0 ∧ L.trace=0 ∧ L.det= -(u^2)-v^2-A.det ∧
      (A*L).trace=2*(u*v) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [shiftTr22,Matrix.trace_add,hp,hq]
    ring
  · rw [shiftTr22,Matrix.trace_sub,hp,hq]
    ring
  · let A := originalTautDiagShift22 (P+Q) v
    let L := originalTautDiagShift22 (P-Q) u
    change L.det= -(u^2)-v^2-A.det
    calc
      L.det = (L.det+A.det)-A.det := by ring
      _ = _ := by rw [pencilDetSum22 P Q u v,hp,hq,zp,zq]; ring
  · rw [pencilTrace22,hp,hq,zp,zq]
    ring

/-- Rank-one coordinates of extra/first/pos/neg and the two actual rank-two
meshes second/fork give every trace in originalTautRankTwoFamilyH22.
The final equality also identifies Y with the literal free UC*Z path plus
the forced full-Cartan correction; the latter is not presupposed.
Z,U are the free column and row; v₁,u₁ the long column and row;
pl,qp and mi,qm the two short-arm pairs. F=u₂ and G=v₂. -/
theorem originalSixTautMeshTraceReads22 (b : Vec S)
    (Z U v₁ u₁ pl qp mi qm : Fin 2 → S) (F G : M₂)
    (extra : originalTautRowCol22 U Z= -(b 0+b 1))
    (first : originalTautRowCol22 u₁ v₁=b 0-b 1)
    (pos : originalTautRowCol22 qp pl= -(b 3-b 4))
    (neg : originalTautRowCol22 qm mi= -(b 3+b 4))
    (second : F*G-Matrix.vecMulVec v₁ u₁-Matrix.vecMulVec Z U =
      (b 1-b 2) • (1 : M₂))
    (fork : Matrix.vecMulVec pl qp+Matrix.vecMulVec mi qm-G*F =
      (b 2-b 3) • (1 : M₂)) :
    let P := Matrix.vecMulVec Z U
    let Q := Matrix.vecMulVec v₁ u₁
    let A := originalTautDiagShift22 (P+Q) (b 1)
    let L := originalTautDiagShift22 (P-Q) (b 0)
    let R := originalTautDiagShift22 (Matrix.vecMulVec pl qp-Matrix.vecMulVec mi qm) (-(b 4))
    let D := originalTautDiagShift22 (F*R*G) (b 3*b 4)
    let Y := -A.det
    let a := -(b 0+b 1)
    A.trace=0 ∧ L.trace=0 ∧ D.trace=0 ∧
    (A*A).trace=2*Y ∧ (L*L).trace=2*(b 0^2+b 1^2-Y) ∧
    (D*D).trace=2*(Y^2-(b 2^2+b 3^2+b 4^2)*Y+
      (b 2^2*b 3^2+b 2^2*b 4^2+b 3^2*b 4^2)) ∧
    (A*L).trace=2*(b 0*b 1) ∧ (A*D).trace=2*(b 2*b 3*b 4) ∧
    Y=(P*(F*G)).trace+b 0^2-a*(a+b 1-b 2) := by
  let P := Matrix.vecMulVec Z U
  let Q := Matrix.vecMulVec v₁ u₁
  let V := Matrix.vecMulVec pl qp
  let W := Matrix.vecMulVec mi qm
  let A := originalTautDiagShift22 (P+Q) (b 1)
  let L := originalTautDiagShift22 (P-Q) (b 0)
  let B := originalTautDiagShift22 (V+W) (b 3)
  let R := originalTautDiagShift22 (V-W) (-(b 4))
  let D := originalTautDiagShift22 (F*R*G) (b 3*b 4)
  have tP : P.trace= -(b 0+b 1) := (lineTrace22 Z U).trans extra
  have tQ : Q.trace=b 0-b 1 := (lineTrace22 v₁ u₁).trans first
  have tV : V.trace= -(-(b 4)+b 3) := calc
    _ = -(b 3-b 4) := (lineTrace22 pl qp).trans pos
    _ = _ := by ring
  have tW : W.trace= -(b 4)-b 3 := calc
    _ = -(b 3+b 4) := (lineTrace22 mi qm).trans neg
    _ = _ := by ring
  obtain ⟨ta,tl,dl,al⟩ := leafPencil22 P Q (b 0) (b 1)
    tP tQ (lineDet22 Z U) (lineDet22 v₁ u₁)
  obtain ⟨tb,tr,dr,br⟩ := leafPencil22 V W (-(b 4)) (b 3)
    tV tW (lineDet22 pl qp) (lineDet22 mi qm)
  change A.trace=0 at ta
  change L.trace=0 at tl
  change B.trace=0 at tb
  change R.trace=0 at tr
  change L.det= -(b 0^2)-b 1^2-A.det at dl
  change R.det= -((-(b 4))^2)-b 3^2-B.det at dr
  change (A*L).trace=2*(b 0*b 1) at al
  change (B*R).trace=2*((-(b 4))*b 3) at br
  have fg : F*G=(b 1-b 2) • (1 : M₂)+P+Q :=
    sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp second)
  have left : A=originalTautDiagShift22 (F*G) (b 2) := by
    change P+Q+b 1 • (1 : M₂) = F*G+b 2 • 1
    rw [fg,sub_smul]
    abel
  have right : B=originalTautDiagShift22 (G*F) (b 2) := by
    change V+W+b 3 • (1 : M₂) = G*F+b 2 • 1
    have eqVW : V+W=(b 2-b 3) • (1 : M₂)+G*F := sub_eq_iff_eq_add.mp fork
    rw [eqVW,sub_smul]
    abel
  obtain ⟨db,td,ad,dd⟩ := middleRead22 F G R (b 2) (b 3*b 4) A B left right
  change D.trace=(B*R).trace-b 2*R.trace+2*(b 3*b 4) at td
  change (A*D).trace=(B.trace-b 2)*(B*R).trace-B.det*R.trace+(b 3*b 4)*A.trace at ad
  change D.det=(A.det-b 2*A.trace+b 2^2)*R.det+
    (b 3*b 4)*((B*R).trace-b 2*R.trace)+(b 3*b 4)^2 at dd
  have td₀ : D.trace=0 := by rw [td,br,tr]; ring
  refine ⟨ta,tl,td₀,?_,?_,?_,al,?_,?_⟩
  · change (A*A).trace=2*(-A.det)
    rw [traceSquare22,ta]
    ring
  · change (L*L).trace=2*(b 0^2+b 1^2-(-A.det))
    rw [traceSquare22,tl,dl]
    ring
  · change (D*D).trace=2*((-A.det)^2-(b 2^2+b 3^2+b 4^2)*(-A.det)+
      (b 2^2*b 3^2+b 2^2*b 4^2+b 3^2*b 4^2))
    rw [traceSquare22,td₀,dd,ta,dr,db,br,tr]
    ring
  · change (A*D).trace=2*(b 2*b 3*b 4)
    rw [ad,tb,br,tr,ta]
    ring
  · change -(originalTautDiagShift22 (P+Q) (b 1)).det =
      (P*(F*G)).trace+b 0^2-(-(b 0+b 1))*(-(b 0+b 1)+b 1-b 2)
    rw [pencilY22,fg,firstPath22,tP,tQ,lineDet22 Z U,lineDet22 v₁ u₁]
    ring

#print axioms originalSixTautMeshTraceReads22
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
