import HigherReconstruction.HR67SameFFiniteCechBaseCutAffineApplicability

/-! The literal section isomorphism of the original f-inverse-image
slot and its cut-cover intersection. Both opens are converted to
their own top sections and use the inverse of the checked scheme
isomorphism. A square of actual restricted scheme maps transports
the corresponding appLE maps, with no derived input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

def nativeSameFCechCutSectionsOfOverIso {A B : Scheme.{u}} (U : A.Opens) (V : B.Opens)
    (e : U.toScheme ≅ V.toScheme) : Γ(A, U) ≅ Γ(B, V) :=
  U.topIso.symm ≪≫ asIso e.inv.appTop ≪≫ V.topIso

theorem nativeSameFCechCutSectionsOfOverIso_resLE_square
    {A₀ A₁ B₀ B₁ : Scheme.{u}} (p : A₁ ⟶ A₀) (q : B₁ ⟶ B₀)
    (U₀ : A₀.Opens) (U₁ : A₁.Opens) (V₀ : B₀.Opens) (V₁ : B₁.Opens)
    (hp : U₁ ≤ p ⁻¹ᵁ U₀) (hq : V₁ ≤ q ⁻¹ᵁ V₀)
    (e₀ : U₀.toScheme ≅ V₀.toScheme) (e₁ : U₁.toScheme ≅ V₁.toScheme)
    (comm : p.resLE U₀ U₁ hp ≫ e₀.hom = e₁.hom ≫ q.resLE V₀ V₁ hq) :
    p.appLE U₀ U₁ hp ≫ (nativeSameFCechCutSectionsOfOverIso U₁ V₁ e₁).hom =
      (nativeSameFCechCutSectionsOfOverIso U₀ V₀ e₀).hom ≫ q.appLE V₀ V₁ hq := by
  let P := p.resLE U₀ U₁ hp
  let Q := q.resLE V₀ V₁ hq
  have hi : e₁.inv ≫ P = Q ≫ e₀.inv := by
    apply (cancel_mono e₀.hom).mp
    calc
      _ = e₁.inv ≫ (P ≫ e₀.hom) := Category.assoc _ _ _
      _ = e₁.inv ≫ (e₁.hom ≫ Q) := congrArg (fun k => e₁.inv ≫ k) comm
      _ = Q := e₁.inv_hom_id_assoc Q
      _ = Q ≫ (e₀.inv ≫ e₀.hom) := by rw [e₀.inv_hom_id, Category.comp_id]
      _ = _ := (Category.assoc _ _ _).symm
  have ht : P.appTop ≫ e₁.inv.appTop = e₀.inv.appTop ≫ Q.appTop :=
    congrArg (fun k : V₁.toScheme ⟶ U₀.toScheme => k.appTop) hi
  have hP : U₀.topIso.inv ≫ P.appTop = p.appLE U₀ U₁ hp ≫ U₁.topIso.inv :=
    (arrowResLEAppIso p U₀ U₁ hp).inv.w
  have hQ : V₀.topIso.hom ≫ q.appLE V₀ V₁ hq = Q.appTop ≫ V₁.topIso.hom :=
    (arrowResLEAppIso q V₀ V₁ hq).hom.w
  have h :
      p.appLE U₀ U₁ hp ≫ (U₁.topIso.inv ≫ e₁.inv.appTop ≫ V₁.topIso.hom) =
        (U₀.topIso.inv ≫ e₀.inv.appTop ≫ V₀.topIso.hom) ≫ q.appLE V₀ V₁ hq := by
    calc
      _ = (p.appLE U₀ U₁ hp ≫ U₁.topIso.inv) ≫ (e₁.inv.appTop ≫ V₁.topIso.hom) :=
        (Category.assoc _ _ _).symm
      _ = (U₀.topIso.inv ≫ P.appTop) ≫ (e₁.inv.appTop ≫ V₁.topIso.hom) :=
        congrArg (fun k : Γ(A₀, U₀) ⟶ Γ(U₁, ⊤) => k ≫ (e₁.inv.appTop ≫ V₁.topIso.hom))
          hP.symm
      _ = U₀.topIso.inv ≫ (P.appTop ≫ e₁.inv.appTop) ≫ V₁.topIso.hom := by
        simp only [Category.assoc]
      _ = U₀.topIso.inv ≫ (e₀.inv.appTop ≫ Q.appTop) ≫ V₁.topIso.hom :=
        congrArg (fun k : Γ(U₀, ⊤) ⟶ Γ(V₁, ⊤) => U₀.topIso.inv ≫ k ≫ V₁.topIso.hom) ht
      _ = U₀.topIso.inv ≫ e₀.inv.appTop ≫ (Q.appTop ≫ V₁.topIso.hom) := by
        simp only [Category.assoc]
      _ = U₀.topIso.inv ≫ e₀.inv.appTop ≫ (V₀.topIso.hom ≫ q.appLE V₀ V₁ hq) :=
        congrArg (fun k : Γ(V₀, ⊤) ⟶ Γ(B₁, V₁) => U₀.topIso.inv ≫ e₀.inv.appTop ≫ k) hQ.symm
      _ = _ := by simp only [Category.assoc]
  simpa only [nativeSameFCechCutSectionsOfOverIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Category.assoc] using h

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteCechBaseCutSectionIso (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    Γ(U, (U.ι ≫ f) ⁻¹ᵁ W) ≅ Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W s) :=
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  nativeSameFCechCutSectionsOfOverIso ((U.ι ≫ f) ⁻¹ᵁ W)
    (nativeSameFFiniteCechBaseCutSlotOpen f W s) (nativeSameFFiniteCechBaseCutSlotIso f W s)

#print axioms nativeSameFCechCutSectionsOfOverIso_resLE_square
#print axioms nativeSameFFiniteCechBaseCutSectionIso
end HigherReconstruction.D5ActualAffine
end
