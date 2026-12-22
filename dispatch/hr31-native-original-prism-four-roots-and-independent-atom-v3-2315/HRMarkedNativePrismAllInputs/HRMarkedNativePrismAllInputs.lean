import HigherReconstruction.HRMarkedPrismAtomExtendLinear31
import HigherReconstruction.HRMarkedNativeGraphPrism
import HigherReconstruction.HRMarkedGraphPrismScanLinear
import HigherReconstruction.DiagonalSignedTotal

/-!
# The native original seam prism on every actual homogeneous word

The graded native reader was constructed on the original glyph
basis. Pointwise linearity of the full actual prism now extends
that read to arbitrary literal homogeneous words. The two frames
remain distinct throughout: spell takes the reduced frame, and
the coefficient is encoded in the ordinary frame.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered Table.Walk Table.Graph PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A B : Type v} [Field k]
  {g : A → ℤ} {h : B → ℤ} {D : RawDG k g} {E : RawDG k h}
  {U V : DiagonalDGA.Algebra.{u,max u v} k}
  (N : Frame D U) (P : Frame E V)
  (F : (Table.single U).Embedding (Table.single V)) {r q n : ℤ}
  {x y z d : Unit}
set_option maxHeartbeats 3900000
set_option maxRecDepth 7900

def auditPrismLiteral (f : TermsAt (glue F) r) (u : Walk (Table.single U) x y) : L k B :=
  P.encode (u.deg+(r-1)) (auditSeamPrism F f u (u.deg+(r-1)))

theorem audit_prism_literal_at (f : TermsAt (glue F) r) (u : Walk (Table.single U) x y)
    (hu : u.deg+(r-1)=n) :
    P.encode n (auditSeamPrism F f u n) = auditPrismLiteral P F f u := by
  subst n
  rfl

private theorem auditPrismAtomExtend (f : TermsAt (glue F) r) (hf : Multilinear f)
    (v : Walk (Table.single U) y z) (u : Walk (Table.single U) x d)
    (a : U.c.X q)
    (H : ∀ (b : U.c.X q) (i : A), N.encode q b=letter₀ k i →
      auditPrismLiteral P F f (v.append (.cons b u)) =
        corestrict (auditNativeGraphPrism N P F f (spell N (v.append (.cons b u))))) :
    auditPrismLiteral P F f (v.append (.cons a u)) =
      corestrict (auditNativeGraphPrism N P F f (spell N (v.append (.cons a u)))) := by
  obtain ⟨e,he⟩ := audit_original_graph_prism_multilinear F f hf (p:=q) v u rfl
  let Q := (P.encode _).comp e
  let R := corestrict.comp (auditNativeGraphPrism N P F f)
  let G : U.c.X q →ₗ[k] L k B :=
    { toFun := fun b => R (spell N v * (letter (N.encode q b) * spell N u))
      map_add' := fun b c => by rw [map_add,map_add,add_mul,mul_add,map_add]
      map_smul' := fun s b => by
        change _ = s • _
        rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm,map_smul] }
  have E₀ (b) : Q b = auditPrismLiteral P F f (v.append (.cons b u)) := by
    dsimp only [Q,LinearMap.comp_apply]
    refine (congrArg (P.encode _) (he b).symm).trans ?_
    exact audit_prism_literal_at P F f _ (by rw [deg_append,deg_cons])
  have E₁ (b) : G b = corestrict (auditNativeGraphPrism N P F f
      (spell N (v.append (.cons (z:=y) b u)))) := by
    rw [spell_append,spell_cons]
    rfl
  rw [← E₀,← E₁]
  refine (MonoObject.plain N).audit_atom_ext_linear31 (x:=false) (y:=false) (p:=q) Q G ?_ a
  intro b i hi
  exact (E₀ b).trans ((H b i hi).trans (E₁ b).symm)

theorem audit_native_prism_all_input_literal (f : TermsAt (glue F) r) (hf : Multilinear f)
    (u : Walk (Table.single U) x y) (w : List A) :
    auditPrismLiteral P F f ((glyphs N w).append u) =
      corestrict (auditNativeGraphPrism N P F f (spell N ((glyphs N w).append u))) := by
  induction u generalizing w with
  | nil =>
    rw [final_nil,spell_glyphs,audit_native_graph_prism_word]
    change _ = corestrict (letter (auditPrismLiteral P F f (glyphs N w)))
    rw [cogenerator]
  | @cons i l j a u ih =>
    apply auditPrismAtomExtend N P F f hf
    intro b c e
    have dj : g c+1=j := by
      have m := N.grade b c (by rw [e]; simp [letter₀])
      omega
    subst j
    have hb : b=atom N c := N.injective _ (e.trans (enc_atom N c).symm)
    subst b
    have K := ih (w++[c])
    rw [final_cons] at K
    exact K

theorem audit_native_prism_all_input_read (f : TermsAt (glue F) r) (hf : Multilinear f)
    (u : Walk (Table.single U) x y) (hu : u.deg+(r-1)=n) :
    P.encode n (auditSeamPrism F f u n) =
      corestrict (auditNativeGraphPrism N P F f (spell N u)) := by
  rw [audit_prism_literal_at P F f u hu]
  exact audit_native_prism_all_input_literal N P F f hf u []

#print axioms audit_prism_literal_at
#print axioms audit_native_prism_all_input_literal
#print axioms audit_native_prism_all_input_read
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
