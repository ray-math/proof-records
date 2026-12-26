import ProofLab.Erdos1011FamilyRelabel
import ProofLab.Erdos1011LPGraphUniverse

/- Transfer a labelled cycle and the edge count through a graph isomorphism.
   Cycle-preservation is a checked premise (concrete orbit witness). -/

theorem erdos1011_relabel_cycleGraph {s ell : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s) (hell : 2 ≤ ell)
    (hπ : Erdos1011CyclePullback π hle)
    {K : SimpleGraph (Fin s)} (hcyc : Erdos1011.cycleGraph s ell ≤ K) :
    Erdos1011.cycleGraph s ell ≤ K.comap π.symm := by
  have hstep : ∀ i : Fin ell, (K.comap π.symm).Adj
      (Fin.castLE hle i) (Fin.castLE hle (erdos1011CycleNextFin i)) := by
    intro i
    obtain ⟨j,hj⟩ := hπ i
    have hjAdj : K.Adj (Fin.castLE hle j)
        (Fin.castLE hle (erdos1011CycleNextFin j)) := by
      exact erdos1011_lp_cycle_adj hell j.isLt hcyc
        (Fin.castLE hle j).isLt (Fin.castLE hle (erdos1011CycleNextFin j)).isLt
    change K.Adj (π.symm (Fin.castLE hle i))
      (π.symm (Fin.castLE hle (erdos1011CycleNextFin i)))
    rcases hj with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rwa [h0,h1]
    · rw [h0,h1]; exact hjAdj.symm
  have hnext : ∀ i : Fin ell,
      (erdos1011CycleNextFin i).val = (i.val+1)%ell := by
    intro i
    unfold erdos1011CycleNextFin
    split
    · rw [Nat.mod_eq_of_lt (by assumption)]
    · have he : i.val+1=ell := by omega
      change 0 = (i.val+1)%ell
      rw [he,Nat.mod_self]
  have hdir : ∀ (u v : Fin s), u.val<ell → (u.val+1)%ell=v.val →
      (K.comap π.symm).Adj u v := by
    intro u v hu huv
    let i : Fin ell := ⟨u.val,hu⟩
    have hu' : Fin.castLE hle i = u := Fin.ext rfl
    have hv' : Fin.castLE hle (erdos1011CycleNextFin i) = v := by
      apply Fin.ext
      change (erdos1011CycleNextFin i).val = v.val
      rw [hnext]
      exact huv
    rw [← hu',← hv']
    exact hstep i
  intro u v hadj
  change u ≠ v ∧ (Erdos1011.cycleRel s ell u v ∨ Erdos1011.cycleRel s ell v u) at hadj
  rcases hadj.2 with h | h
  · rcases h with ⟨hu,hv,hstep' | hstep'⟩
    · exact hdir u v hu hstep'
    · exact (hdir v u hv hstep').symm
  · rcases h with ⟨hv,hu,hstep' | hstep'⟩
    · exact (hdir v u hv hstep').symm
    · exact hdir u v hu hstep'

theorem erdos1011_relabel_graph_edge_card {s : Nat}
    (π : Equiv.Perm (Fin s)) (K : SimpleGraph (Fin s))
    [DecidableRel K.Adj] :
    (K.comap π.symm).edgeFinset.card = K.edgeFinset.card := by
  classical
  exact SimpleGraph.Iso.card_edgeFinset_eq (SimpleGraph.Iso.comap π.symm K)

theorem erdos1011_relabel_graph_triangleFree {s : Nat}
    (π : Equiv.Perm (Fin s)) {K : SimpleGraph (Fin s)} (h : K.CliqueFree 3) :
    (K.comap π.symm).CliqueFree 3 :=
  h.comap (SimpleGraph.Iso.comap π.symm K).isContained

#print axioms erdos1011_relabel_cycleGraph
#print axioms erdos1011_relabel_graph_edge_card
#print axioms erdos1011_relabel_graph_triangleFree
