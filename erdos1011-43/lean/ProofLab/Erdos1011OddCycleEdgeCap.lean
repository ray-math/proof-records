import ProofLab.Erdos1011LPGraphEdgeCount
import ProofLab.Erdos1011CycleGraphRelabel
import ProofLab.Erdos1011ConcreteRelabel
import CycleIncidence
import UpperOddCycle

/- The stronger nonbipartite triangle-free edge budgets used by the LP
   structural cases. For a labelled seven-cycle use incidence + exterior
   Mantel. A chord of a nine-cycle produces a shorter odd cycle. -/
open SimpleGraph

theorem erdos1011_cycle_incidence_mantel {s ell : Nat}
    (hell : 2 ≤ ell) (hle : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph s ell ≤ K) :
    K.edgeFinset.card ≤ ell * (ell / 2) / 2 + (s - ell) * (ell / 2) + (s - ell)^2/4 := by
  classical
  let B := (Erdos1011.Extension.cycleVertices hle)ᶜ
  have hcard : B.card = s - ell := by simp [B,Erdos1011.Extension.cycleVertices,Finset.card_compl]
  have htriB : (K.induce (B : Set (Fin s))).CliqueFree 3 :=
    htri.comap (Embedding.induce (G := K) (B : Set (Fin s))).isContained
  have hb := htriB.card_edgeFinset_le
  rw [turanNumber_two, Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, hcard] at hb
  have hout : Erdos1011.adjPairCount K B B ≤ 2 * ((s-ell)^2/4) := by
    rw [Erdos1011.adjPairCount_self_eq_twice_induce_edgeFinset_card]
    omega
  exact Erdos1011.Extension.edges_from_cycle_incidence hell hle K htri hcyc hout

theorem erdos1011_c9_no_chord_cap {s : Nat} (hs : s = 9 ∨ s = 10)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s 9 ≤ K)
    (hno : ∀ i j : Fin s, i.val < j.val → j.val < 9 → K.Adj i j →
      (Erdos1011.cycleGraph s 9).Adj i j) :
    K.edgeFinset.card ≤ 9 + (s-9)*9 := by
  have hp : (erdos1011LPAllOrderedPairs s).Perm
      (erdos1011LPCycleOrderedPairs 9 ++ erdos1011LPNonCloseCand s 9) := by
    rcases hs with rfl | rfl <;> decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 9) (by omega) hcyc hp
  have hcnt : (erdos1011CandPairs s 9).countP (fun e => erdos1011LPGraphEdge 9 K e.1 e.2) ≤
      (erdos1011CandPairs s 9).countP (fun e => decide (9 ≤ e.2)) := by
    apply List.countP_mono_left
    intro e hm hE
    by_contra hn
    have hj : e.2 < 9 := by simpa only [decide_eq_true_eq,not_le] using hn
    have h := erdos1011_mem_candPairs hm
    have hadj := erdos1011_lp_graphEdge_adj (by omega : e.1 < s) h.2.1 hE
    have hc := hno _ _ h.1 hj hadj
    change (⟨e.1,by omega⟩ : Fin s) ≠ ⟨e.2,h.2.1⟩ ∧
      (Erdos1011.cycleRel s 9 ⟨e.1,by omega⟩ ⟨e.2,h.2.1⟩ ∨ Erdos1011.cycleRel s 9 ⟨e.2,h.2.1⟩ ⟨e.1,by omega⟩) at hc
    unfold Erdos1011.cycleRel at hc
    rcases hc.2 with hh | hh
    · rcases hh with ⟨_,_,hh | hh⟩
      · have hsucc : e.2 = e.1+1 := by change (e.1+1)%9 = e.2 at hh; omega
        have hcy : erdos1011IsCyclePair 9 e.1 e.2 = true := by simp [erdos1011IsCyclePair,hsucc]; omega
        rw [hcy] at h
        simp at h
      · have hclose : e.1 = 0 ∧ e.2 = 8 := by change (e.2+1)%9 = e.1 at hh; omega
        simp [erdos1011LPGraphEdge,hclose.1,hclose.2] at hE
    · rcases hh with ⟨_,_,hh | hh⟩
      · have hclose : e.1 = 0 ∧ e.2 = 8 := by change (e.2+1)%9 = e.1 at hh; omega
        simp [erdos1011LPGraphEdge,hclose.1,hclose.2] at hE
      · have hsucc : e.2 = e.1+1 := by change (e.1+1)%9 = e.2 at hh; omega
        have hcy : erdos1011IsCyclePair 9 e.1 e.2 = true := by simp [erdos1011IsCyclePair,hsucc]; omega
        rw [hcy] at h
        simp at h
  have hcards : (erdos1011CandPairs s 9).countP (fun e => decide (9 ≤ e.2)) = (s-9)*9 := by
    rcases hs with rfl | rfl <;> decide +kernel
  omega

#print axioms erdos1011_cycle_incidence_mantel
#print axioms erdos1011_c9_no_chord_cap

theorem erdos1011_c9_chord_shortens_9
    {K : SimpleGraph (Fin 9)} (hcyc : Erdos1011.cycleGraph 9 9 ≤ K)
    (i j : Fin 9) (hi : i.val < j.val) (hj : j.val < 9)
    (hn : ¬ (Erdos1011.cycleGraph 9 9).Adj i j) (ha : K.Adj i j) :
    ∃ m : Nat, (m=3 ∨ m=5 ∨ m=7) ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011.cycleGraph 9 m ≤ K.comap π := by
  have hpair : (i.val,j.val) ∈ ([(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,4), (2,5), (2,6), (2,7), (2,8), (3,5), (3,6), (3,7), (3,8), (4,6), (4,7), (4,8), (5,7), (5,8), (6,8)] : List (Nat × Nat)) := by
    have hfinite : ∀ a b : Fin 9, a.val < b.val → b.val < 9 →
        ¬ (Erdos1011.cycleGraph 9 9).Adj a b →
        (a.val,b.val) ∈ ([(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,4), (2,5), (2,6), (2,7), (2,8), (3,5), (3,6), (3,7), (3,8), (4,6), (4,7), (4,8), (5,7), (5,8), (6,8)] : List (Nat × Nat)) := by decide +kernel
    exact hfinite i j hi hj hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
  rcases hpair with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hi' : i = (0 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (2 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8] ![0,1,2,3,4,5,6,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 2) ∨ (π a = 2 ∧ π b = 0) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (3 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![3,4,5,6,7,8,0,1,2] ![6,7,8,0,1,2,3,4,5] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 3) ∨ (π a = 3 ∧ π b = 0) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (4 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8] ![0,1,2,3,4,5,6,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 4) ∨ (π a = 4 ∧ π b = 0) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![5,6,7,8,0,1,2,3,4] ![4,5,6,7,8,0,1,2,3] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 0) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8] ![0,1,2,3,4,5,6,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 0) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6] ![2,3,4,5,6,7,8,0,1] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 0) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (3 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![1,2,3,0,4,5,6,7,8] ![3,0,1,2,4,5,6,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 3) ∨ (π a = 3 ∧ π b = 1) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (4 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![4,5,6,7,8,0,1,2,3] ![5,6,7,8,0,1,2,3,4] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 4) ∨ (π a = 4 ∧ π b = 1) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![1,2,3,4,5,0,6,7,8] ![5,0,1,2,3,4,6,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 1) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5] ![3,4,5,6,7,8,0,1,2] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 1) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![1,2,3,4,5,6,7,0,8] ![7,0,1,2,3,4,5,6,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 1) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7] ![1,2,3,4,5,6,7,8,0] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 1) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (4 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,8] ![3,4,0,1,2,5,6,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 4) ∨ (π a = 4 ∧ π b = 2) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![5,6,7,8,0,1,2,3,4] ![4,5,6,7,8,0,1,2,3] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 2) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8] ![5,6,0,1,2,3,4,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 2) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6] ![2,3,4,5,6,7,8,0,1] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 2) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![2,3,4,5,6,7,8,0,1] ![7,8,0,1,2,3,4,5,6] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 2) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![3,4,5,0,1,2,6,7,8] ![3,4,5,0,1,2,6,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 3) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5] ![3,4,5,6,7,8,0,1,2] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 3) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![3,4,5,6,7,0,1,2,8] ![5,6,7,0,1,2,3,4,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 3) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7] ![1,2,3,4,5,6,7,8,0] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 3) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (4 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8] ![3,4,5,6,0,1,2,7,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 4 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 4) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (4 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6] ![2,3,4,5,6,7,8,0,1] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 4 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 4) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (4 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![4,5,6,7,8,0,1,2,3] ![5,6,7,8,0,1,2,3,4] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 5).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 4 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 4) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (5 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![5,6,7,0,1,2,3,4,8] ![3,4,5,6,7,0,1,2,8] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 5 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 5) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (5 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7] ![1,2,3,4,5,6,7,8,0] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 7).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 5 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 5) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (6 : Fin 9) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 9) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 9) := erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5] ![3,4,5,6,7,8,0,1,2] (by decide) (by decide)
    have hh : ∀ a b : Fin 9, (Erdos1011.cycleGraph 9 3).Adj a b →
        (Erdos1011.cycleGraph 9 9).Adj (π a) (π b) ∨
        (π a = 6 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 6) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm

#print axioms erdos1011_c9_chord_shortens_9

theorem erdos1011_c9_chord_shortens_10
    {K : SimpleGraph (Fin 10)} (hcyc : Erdos1011.cycleGraph 10 9 ≤ K)
    (i j : Fin 10) (hi : i.val < j.val) (hj : j.val < 9)
    (hn : ¬ (Erdos1011.cycleGraph 10 9).Adj i j) (ha : K.Adj i j) :
    ∃ m : Nat, (m=3 ∨ m=5 ∨ m=7) ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011.cycleGraph 10 m ≤ K.comap π := by
  have hpair : (i.val,j.val) ∈ ([(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,4), (2,5), (2,6), (2,7), (2,8), (3,5), (3,6), (3,7), (3,8), (4,6), (4,7), (4,8), (5,7), (5,8), (6,8)] : List (Nat × Nat)) := by
    have hfinite : ∀ a b : Fin 10, a.val < b.val → b.val < 9 →
        ¬ (Erdos1011.cycleGraph 10 9).Adj a b →
        (a.val,b.val) ∈ ([(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,4), (2,5), (2,6), (2,7), (2,8), (3,5), (3,6), (3,7), (3,8), (4,6), (4,7), (4,8), (5,7), (5,8), (6,8)] : List (Nat × Nat)) := by decide +kernel
    exact hfinite i j hi hj hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
  rcases hpair with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hi' : i = (0 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (2 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 2) ∨ (π a = 2 ∧ π b = 0) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (3 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![3,4,5,6,7,8,0,1,2,9] ![6,7,8,0,1,2,3,4,5,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 3) ∨ (π a = 3 ∧ π b = 0) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (4 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 4) ∨ (π a = 4 ∧ π b = 0) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![5,6,7,8,0,1,2,3,4,9] ![4,5,6,7,8,0,1,2,3,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 0) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 0) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (0 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6,9] ![2,3,4,5,6,7,8,0,1,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 0 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 0) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (3 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![1,2,3,0,4,5,6,7,8,9] ![3,0,1,2,4,5,6,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 3) ∨ (π a = 3 ∧ π b = 1) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (4 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![4,5,6,7,8,0,1,2,3,9] ![5,6,7,8,0,1,2,3,4,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 4) ∨ (π a = 4 ∧ π b = 1) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![1,2,3,4,5,0,6,7,8,9] ![5,0,1,2,3,4,6,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 1) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5,9] ![3,4,5,6,7,8,0,1,2,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 1) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![1,2,3,4,5,6,7,0,8,9] ![7,0,1,2,3,4,5,6,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 1) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (1 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7,9] ![1,2,3,4,5,6,7,8,0,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 1 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 1) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (4 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,8,9] ![3,4,0,1,2,5,6,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 4) ∨ (π a = 4 ∧ π b = 2) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![5,6,7,8,0,1,2,3,4,9] ![4,5,6,7,8,0,1,2,3,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 2) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 2) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6,9] ![2,3,4,5,6,7,8,0,1,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 2) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (2 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![2,3,4,5,6,7,8,0,1,9] ![7,8,0,1,2,3,4,5,6,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 2 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 2) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (5 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![3,4,5,0,1,2,6,7,8,9] ![3,4,5,0,1,2,6,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 5) ∨ (π a = 5 ∧ π b = 3) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5,9] ![3,4,5,6,7,8,0,1,2,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 3) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![3,4,5,6,7,0,1,2,8,9] ![5,6,7,0,1,2,3,4,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 3) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (3 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7,9] ![1,2,3,4,5,6,7,8,0,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 3 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 3) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (4 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (6 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 4 ∧ π b = 6) ∨ (π a = 6 ∧ π b = 4) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (4 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6,9] ![2,3,4,5,6,7,8,0,1,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 4 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 4) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (4 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![4,5,6,7,8,0,1,2,3,9] ![5,6,7,8,0,1,2,3,4,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 5).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 4 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 4) := by decide +kernel
    refine ⟨5,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (5 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (7 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![5,6,7,0,1,2,3,4,8,9] ![3,4,5,6,7,0,1,2,8,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 5 ∧ π b = 7) ∨ (π a = 7 ∧ π b = 5) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (5 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7,9] ![1,2,3,4,5,6,7,8,0,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 7).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 5 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 5) := by decide +kernel
    refine ⟨7,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm
  · have hi' : i = (6 : Fin 10) := Fin.ext (congrArg Prod.fst h)
    have hj' : j = (8 : Fin 10) := Fin.ext (congrArg Prod.snd h)
    subst i
    subst j
    let π : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5,9] ![3,4,5,6,7,8,0,1,2,9] (by decide) (by decide)
    have hh : ∀ a b : Fin 10, (Erdos1011.cycleGraph 10 3).Adj a b →
        (Erdos1011.cycleGraph 10 9).Adj (π a) (π b) ∨
        (π a = 6 ∧ π b = 8) ∨ (π a = 8 ∧ π b = 6) := by decide +kernel
    refine ⟨3,by decide,π,?_⟩
    intro a b hab
    change K.Adj (π a) (π b)
    rcases hh a b hab with hc | ⟨ha',hb'⟩ | ⟨ha',hb'⟩
    · exact hcyc hc
    · rwa [ha',hb']
    · rw [ha',hb']; exact ha.symm

#print axioms erdos1011_c9_chord_shortens_10

theorem erdos1011_c9_edge_cap_9
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 9 9 ≤ K) :
    K.edgeFinset.card ≤ 17 := by
  classical
  by_cases h : ∃ i j : Fin 9, i.val < j.val ∧ j.val < 9 ∧
      ¬ (Erdos1011.cycleGraph 9 9).Adj i j ∧ K.Adj i j
  · obtain ⟨i,j,hi,hj,hn,ha⟩ := h
    obtain ⟨m,hm,π,hcycle⟩ := erdos1011_c9_chord_shortens_9 hcyc i j hi hj hn ha
    have ht : (K.comap π).CliqueFree 3 := by
      have tt := erdos1011_relabel_graph_triangleFree π.symm htri
      simpa using tt
    have he : (K.comap π).edgeFinset.card = K.edgeFinset.card := by
      have ee := erdos1011_relabel_graph_edge_card π.symm K
      simpa using ee
    rcases hm with rfl | rfl | rfl
    · exfalso
      exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle (by decide : (Erdos1011.cycleGraph 9 3).Adj 0 1),
         hcycle (by decide : (Erdos1011.cycleGraph 9 3).Adj 0 2),
         hcycle (by decide : (Erdos1011.cycleGraph 9 3).Adj 1 2)⟩)
    · have hh := Erdos1011.edges_of_pentagon (by decide : 5 ≤ 9) (by decide) ht hcycle
      omega
    · have hh := erdos1011_cycle_incidence_mantel (by decide : 2 ≤ 7) (by decide : 7 ≤ 9) ht hcycle
      omega
  · have hno : ∀ i j : Fin 9, i.val < j.val → j.val < 9 → K.Adj i j →
        (Erdos1011.cycleGraph 9 9).Adj i j := by
      intro i j hi hj ha
      by_contra hn
      exact h ⟨i,j,hi,hj,hn,ha⟩
    have he := erdos1011_c9_no_chord_cap (s := 9) (by decide) hcyc hno
    omega

#print axioms erdos1011_c9_edge_cap_9

theorem erdos1011_c9_edge_cap_10
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 10 9 ≤ K) :
    K.edgeFinset.card ≤ 21 := by
  classical
  by_cases h : ∃ i j : Fin 10, i.val < j.val ∧ j.val < 9 ∧
      ¬ (Erdos1011.cycleGraph 10 9).Adj i j ∧ K.Adj i j
  · obtain ⟨i,j,hi,hj,hn,ha⟩ := h
    obtain ⟨m,hm,π,hcycle⟩ := erdos1011_c9_chord_shortens_10 hcyc i j hi hj hn ha
    have ht : (K.comap π).CliqueFree 3 := by
      have tt := erdos1011_relabel_graph_triangleFree π.symm htri
      simpa using tt
    have he : (K.comap π).edgeFinset.card = K.edgeFinset.card := by
      have ee := erdos1011_relabel_graph_edge_card π.symm K
      simpa using ee
    rcases hm with rfl | rfl | rfl
    · exfalso
      exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle (by decide : (Erdos1011.cycleGraph 10 3).Adj 0 1),
         hcycle (by decide : (Erdos1011.cycleGraph 10 3).Adj 0 2),
         hcycle (by decide : (Erdos1011.cycleGraph 10 3).Adj 1 2)⟩)
    · have hh := Erdos1011.edges_of_pentagon (by decide : 5 ≤ 10) (by decide) ht hcycle
      omega
    · have hh := erdos1011_cycle_incidence_mantel (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) ht hcycle
      omega
  · have hno : ∀ i j : Fin 10, i.val < j.val → j.val < 9 → K.Adj i j →
        (Erdos1011.cycleGraph 10 9).Adj i j := by
      intro i j hi hj ha
      by_contra hn
      exact h ⟨i,j,hi,hj,hn,ha⟩
    have he := erdos1011_c9_no_chord_cap (s := 10) (by decide) hcyc hno
    omega

#print axioms erdos1011_c9_edge_cap_10
