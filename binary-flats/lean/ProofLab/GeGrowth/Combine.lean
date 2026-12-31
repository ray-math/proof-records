import ProofLab.GeGrowth.Prime
import ProofLab.GeGrowth.Selection
import ProofLab.GeGrowth.BinaryFlat

/-! # Applying binary extraction to the actual ranks of a hereditary family -/

namespace ProofLab.GeGrowth.FlatData.Presentation

open Real Finset
variable {M : Type*} {D : FlatData M} (P : D.Presentation)
include P

theorem finiteExtraction : D.FiniteExtraction P.supports := by
  intro L d hd
  obtain ⟨δ, hδ, N, H⟩ := binary_flat_threshold L d hd
  refine ⟨δ, hδ, N, ?_⟩
  intro n hn x hr hl _ hK hR hlog
  obtain ⟨B, R, hb, heq, hj⟩ := P.representatives x
  have hc : B.card = n := (P.rank x B hb).trans hr
  have hs (X : Set (Fin (D.size x))) (hi : (P.mat x).Indep X) (hx : X.ncard = d) :
      ((P.mat x).closure X).ncard ≤ L := by
    obtain ⟨y,hy,hr',hc',_⟩ := P.restrict x X hi
    rw [← hc']
    exact hl y hy (hr'.trans hx)
  obtain ⟨T,u,⟨c⟩,hbin⟩ := H _ (P.mat x) B R (by omega)
    (P.ground x) hb hs hj (by simpa only [hc, Fintype.card_fin] using hK)
      (by rwa [heq]) (by rwa [heq, hc])
  exact P.binary_copy x T u c hbin c.anchor_indep.1 c.anchor_indep.2

theorem extraction : D.BinaryExtraction :=
  extraction_of_growth P.supportSpectrum P.finiteExtraction

variable {F : Set M}

theorem classified (hr : P.RecognizesGeometry) (h : D.Minimal F) (hg : D.rate F ≤ 2) :
    F = D.family .free ∨ F = D.family .affine ∨ F = D.family .projective :=
  classify P.extraction (P.primeTwoFlats hr) h hg

theorem optimal (hr : P.RecognizesGeometry) (h : D.Minimal F) (hf : F ≠ D.family .free) :
    1 / 2 ≤ D.ratio F ∧ (D.ratio F = 1 / 2 ↔ F = D.family .affine) :=
  sharp P.extraction (P.primeTwoFlats hr) h hf

end ProofLab.GeGrowth.FlatData.Presentation
