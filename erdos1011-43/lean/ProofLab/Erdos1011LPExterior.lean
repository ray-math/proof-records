import ProofLab.Erdos1011LPRelabelGraphAux

/- Explain exterior restrictions as graph statements invariant under the
   cycle-preserving permutations used by the orbit records. -/
def Erdos1011ExteriorEdgeless {s : Nat} (ell : Nat) (K : SimpleGraph (Fin s)) : Prop :=
  ∀ i j : Fin s, ell ≤ i.val → ell ≤ j.val → ¬K.Adj i j

def Erdos1011ExteriorNoMatching {s : Nat} (ell : Nat) (K : SimpleGraph (Fin s)) : Prop :=
  ∀ i j k l : Fin s, ell ≤ i.val → ell ≤ j.val → ell ≤ k.val → ell ≤ l.val →
    i ≠ k → i ≠ l → j ≠ k → j ≠ l → ¬(K.Adj i j ∧ K.Adj k l)

theorem erdos1011_cycle_pullback_inside {s ell : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s) (hp : Erdos1011CyclePullback π hle)
    (v : Fin s) (hv : v.val < ell) : (π.symm v).val < ell := by
  let i : Fin ell := ⟨v.val,hv⟩
  have hi : Fin.castLE hle i = v := Fin.ext rfl
  obtain ⟨j,h | h⟩ := hp i
  · rw [← hi,h.1]
    exact j.isLt
  · rw [← hi,h.1]
    exact (erdos1011CycleNextFin j).isLt

theorem erdos1011_cycle_pullback_outside {s ell : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s)
    (hp : Erdos1011CyclePullback π.symm hle)
    (v : Fin s) (hv : ell ≤ v.val) : ell ≤ (π.symm v).val := by
  by_contra! h
  have hh := erdos1011_cycle_pullback_inside π.symm hle hp (π.symm v) h
  simp at hh
  omega

theorem erdos1011_exterior_edgeless_relabel {s ell : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s) (hp : Erdos1011CyclePullback π.symm hle)
    {K : SimpleGraph (Fin s)} (h : Erdos1011ExteriorEdgeless ell K) :
    Erdos1011ExteriorEdgeless ell (K.comap π.symm) := by
  intro i j hi hj ha
  exact h _ _ (erdos1011_cycle_pullback_outside π hle hp i hi)
    (erdos1011_cycle_pullback_outside π hle hp j hj) ha

theorem erdos1011_exterior_noMatching_relabel {s ell : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s) (hp : Erdos1011CyclePullback π.symm hle)
    {K : SimpleGraph (Fin s)} (h : Erdos1011ExteriorNoMatching ell K) :
    Erdos1011ExteriorNoMatching ell (K.comap π.symm) := by
  intro i j k l hi hj hk hl hik hil hjk hjl ha
  exact h _ _ _ _ (erdos1011_cycle_pullback_outside π hle hp i hi)
    (erdos1011_cycle_pullback_outside π hle hp j hj)
    (erdos1011_cycle_pullback_outside π hle hp k hk)
    (erdos1011_cycle_pullback_outside π hle hp l hl)
    (fun he => hik (π.symm.injective he)) (fun he => hil (π.symm.injective he))
    (fun he => hjk (π.symm.injective he)) (fun he => hjl (π.symm.injective he)) ha

theorem erdos1011_exterior_edgeless_rows {s ell : Nat} {K : SimpleGraph (Fin s)}
    [DecidableRel K.Adj] (h : Erdos1011ExteriorEdgeless ell K) :
    ∀ e ∈ erdos1011CandPairs s ell, ell ≤ e.1 → erdos1011LPGraphEdge ell K e.1 e.2 = false := by
  intro e he h1
  have hp := erdos1011_mem_candPairs he
  cases hE : erdos1011LPGraphEdge ell K e.1 e.2 with
  | false => rfl
  | true =>
    exfalso
    exact h _ _ h1 (by change ell ≤ e.2; omega) (erdos1011_lp_graphEdge_adj (by omega) hp.2.1 hE)

theorem erdos1011_exterior_noMatching_rows {s ell : Nat} {K : SimpleGraph (Fin s)}
    [DecidableRel K.Adj] (h : Erdos1011ExteriorNoMatching ell K) :
    ∀ e ∈ erdos1011CandPairs s ell, ∀ f ∈ erdos1011CandPairs s ell,
      ell ≤ e.1 → ell ≤ f.1 → e.1 < f.1 →
      e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      ¬ (erdos1011LPGraphEdge ell K e.1 e.2 = true ∧ erdos1011LPGraphEdge ell K f.1 f.2 = true) := by
  intro e he f hf h1 h2 _ h13 h14 h23 h24 ⟨ha,hb⟩
  have hep := erdos1011_mem_candPairs he
  have hfp := erdos1011_mem_candPairs hf
  have hadj := erdos1011_lp_graphEdge_adj (by omega : e.1 < s) hep.2.1 ha
  have hadj' := erdos1011_lp_graphEdge_adj (by omega : f.1 < s) hfp.2.1 hb
  exact h _ _ _ _ h1 (by change ell ≤ e.2; omega) h2 (by change ell ≤ f.2; omega)
    (fun hh => h13 (congrArg Fin.val hh)) (fun hh => h14 (congrArg Fin.val hh))
    (fun hh => h23 (congrArg Fin.val hh)) (fun hh => h24 (congrArg Fin.val hh)) ⟨hadj,hadj'⟩

#print axioms erdos1011_cycle_pullback_inside
#print axioms erdos1011_cycle_pullback_outside
#print axioms erdos1011_exterior_edgeless_relabel
#print axioms erdos1011_exterior_noMatching_relabel
#print axioms erdos1011_exterior_edgeless_rows
#print axioms erdos1011_exterior_noMatching_rows
