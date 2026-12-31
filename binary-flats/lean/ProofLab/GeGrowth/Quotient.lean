import ProofLab.GeGrowth.Raw

/-! # Finite simple matroids up to relabelling

The equivalence relation uses a rank-preserving flat embedding. We prove
that this amounts exactly to a bijection preserving independent sets.
-/

namespace ProofLab.GeGrowth
noncomputable section

namespace Raw
variable {x y z : Raw}

def Below (x y : Raw) := ∃ f, x.Emb y f
def Same (x y : Raw) := x.rank = y.rank ∧ x.Below y

theorem Below.refl (x : Raw) : x.Below x := ⟨id, Emb.refl _⟩

theorem Below.trans (h : x.Below y) (k : y.Below z) : x.Below z := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨_,hg⟩ := k
  exact ⟨_, hf.trans hg⟩

theorem Same.symm (h : x.Same y) : y.Same x := by
  obtain ⟨hr, _, hf⟩ := h
  exact ⟨hr.symm, _, hf.symm hr⟩

theorem Same.iff_iso : x.Same y ↔ ∃ e : Fin x.size ≃ Fin y.size,
    ∀ I, x.mat.Indep I ↔ y.mat.Indep (e '' I) := by
  constructor
  · rintro ⟨hr, f, hf⟩
    exact ⟨Equiv.ofBijective f (hf.bijective hr), hf.indep⟩
  · rintro ⟨e,he⟩
    have h : x.Emb y e := Emb.of_bijective_indep e.bijective he
    exact ⟨h.rank_le.antisymm (h.inverse e.apply_symm_apply e.symm.injective).rank_le, e, h⟩

theorem Same.size (h : x.Same y) : x.size = y.size := by
  obtain ⟨e,_⟩ := Same.iff_iso.mp h
  simpa using Fintype.card_congr e

def isoSetoid : Setoid Raw where
  r := Same
  iseqv := ⟨fun x => ⟨rfl, Below.refl x⟩, Same.symm,
    fun h k => ⟨h.1.trans k.1, h.2.trans k.2⟩⟩

theorem lower (x : Raw) {n : ℕ} (h : n ≤ x.rank) :
    ∃ y : Raw, y.Below x ∧ y.rank = n := by
  classical
  obtain ⟨B,hB⟩ := x.mat.exists_isBase
  rw [x.rank_eq hB] at h
  obtain ⟨X, hX, hn⟩ := Set.exists_subset_card_eq h
  have hi : x.mat.Indep (X : Set _) := hB.indep.subset hX
  obtain ⟨y, hr, _, f, hf, _⟩ := x.restrict _ hi
  exact ⟨y, ⟨f, hf⟩, hr.trans hn⟩

end Raw

def IsoType := Quotient Raw.isoSetoid

namespace IsoType

def ofRaw : Raw → IsoType := Quotient.mk Raw.isoSetoid
def rep (x : IsoType) : Raw := Quotient.out (s := Raw.isoSetoid) x

theorem ofRaw_rep (x : IsoType) : ofRaw x.rep = x := Quotient.out_eq x

theorem eq_iff (x y : Raw) : ofRaw x = ofRaw y ↔ x.Same y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem repSame (x : Raw) : (ofRaw x).rep.Same x :=
  (eq_iff _ _).mp (ofRaw_rep _)

theorem same_rank {x y : IsoType} (h : x.rep.Below y.rep)
    (hr : x.rep.rank = y.rep.rank) : x = y :=
  (ofRaw_rep x).symm.trans (((eq_iff _ _).mpr ⟨hr,h⟩).trans (ofRaw_rep y))

theorem lower {x : IsoType} {n : ℕ} (h : n ≤ x.rep.rank) :
    ∃ y : IsoType, y.rep.Below x.rep ∧ y.rep.rank = n := by
  obtain ⟨y,hy,hr⟩ := x.rep.lower h
  exact ⟨ofRaw y, (repSame y).2.trans hy, (repSame y).1.trans hr⟩

end IsoType
end
end ProofLab.GeGrowth
