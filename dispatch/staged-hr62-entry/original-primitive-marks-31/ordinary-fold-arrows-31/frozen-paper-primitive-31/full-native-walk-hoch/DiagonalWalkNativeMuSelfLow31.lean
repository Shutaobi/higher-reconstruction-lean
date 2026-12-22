import HigherReconstruction.DiagonalWalkNativeStructureOuterBrace31

/-! The actual native structure has zero self-brace at arities zero
and one. The unary case reads the actual Hom differential twice.
No characteristic assumption or division by two is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z : S} {p q n j : ℤ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 149000

theorem nativeOuterOutput_regrade31 (f : TermsAt L (p+1)) (w : Walk L x y)
    (e : w.deg+(p+1)=j) (h : w.deg+(p+1)+1=n) :
    nativeOuterOutput31 f w h =
      rawDiffTransportLM31 (L.hom x y) ((congrArg (·+1) e).symm.trans h)
        ((L.hom x y).d j (f w e)) := by
  subst j
  rfl

theorem scanLast31_one (f : TermsAt L (p+1)) (v : Walk L y z) (a : (L.hom x y).X q)
    (h : v.deg+(q-1+0)+(p+1)+1=n) :
    scanLast31 f v (.cons a (.nil x)) h=finalFace f v a h := by
  rw [scanLast31_cons,lastStep31_nil,scanLast31_nil,add_zero]

theorem nativeStructure_selfBrace_zero31 (h : (nil (L:=L) x).deg+(1+1+1)=n) :
    brace (nativeStructure31 L) (nativeStructure31 L) (.nil x) h=0 := by
  rw [braceNativeOuter31,front_nil,scanLast31_nil]
  simp [nativeOuterOutput31,nativeStructure31_nil]

theorem nativeStructure_selfBrace_one31 (a : (L.hom x y).X q)
    (h : (cons a (.nil x)).deg+(1+1+1)=n) :
    brace (nativeStructure31 L) (nativeStructure31 L) (.cons a (.nil x)) h=0 := by
  have h₂ : (q+1)+1=n := by rw [deg_cons,deg_nil] at h;omega
  cases h₂
  have e : (cons a (.nil x)).deg+(1+1)=q+1 := by rw [deg_cons,deg_nil];omega
  have h' : (cons a (.nil x)).deg+(1+1)+1=(q+1)+1 := congrArg (·+1) e
  have hd : nativeOuterOutput31 (nativeStructure31 L) (.cons a (.nil x)) h'=0 := by
    rw [nativeOuterOutput_regrade31 (nativeStructure31 L) (.cons a (.nil x)) e h']
    change (L.hom x y).d (q+1) (nativeStructure31 L (.cons a (.nil x)) e)=0
    have h₁ : nativeStructure31 L (.cons a (.nil x)) e= -(L.hom x y).d q a :=
      nativeStructure31_one a e rfl
    rw [h₁,map_neg,(L.hom x y).dd,neg_zero]
  have hf : front (nativeStructure31 L) (.cons a (.nil x)) h'=0 := by
    rw [front_cons,nativeStructure31_nil,map_zero]
    simp [twist]
  have hr : scanLast31 (nativeStructure31 L) (.nil y) (.cons a (.nil x))
      (by rw [deg_nil,zero_add];exact h')=0 := by
    rw [scanLast31_one]
    unfold finalFace
    simp [nativeStructure31_nil,twist]
  rw [braceNativeOuter31,hd,hf,hr]
  simp

#print axioms nativeOuterOutput_regrade31
#print axioms scanLast31_one
#print axioms nativeStructure_selfBrace_zero31
#print axioms nativeStructure_selfBrace_one31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
