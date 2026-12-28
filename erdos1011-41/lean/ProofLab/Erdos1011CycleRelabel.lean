import ProofLab.Erdos1011MaskRelabelPerm
import ProofLab.Erdos1011PricingLPSemantic

/- The undirected cycle condition is isolated from extra graph edges.
   Concrete dihedral/exterior permutations must separately satisfy Pullback. -/

def erdos1011CycleNextFin {ell : Nat} (i : Fin ell) : Fin ell :=
  ⟨if i.val + 1 < ell then i.val + 1 else 0, by
    split <;> omega⟩

def Erdos1011CyclePullback {s ell : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s) : Prop :=
  ∀ i : Fin ell, ∃ j : Fin ell,
    (π.symm (Fin.castLE hle i) = Fin.castLE hle j ∧
      π.symm (Fin.castLE hle (erdos1011CycleNextFin i)) =
        Fin.castLE hle (erdos1011CycleNextFin j)) ∨
    (π.symm (Fin.castLE hle i) = Fin.castLE hle (erdos1011CycleNextFin j) ∧
      π.symm (Fin.castLE hle (erdos1011CycleNextFin i)) = Fin.castLE hle j)

theorem erdos1011_cycle_independent_relabel {s ell m : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s)
    (hcyc : Erdos1011CyclePullback π hle)
    (h : (List.range ell).all (fun i => !(m.testBit i &&
      m.testBit (if i + 1 < ell then i + 1 else 0))) = true) :
    (List.range ell).all (fun i => !((erdos1011RelabelMask s π m).testBit i &&
      (erdos1011RelabelMask s π m).testBit (if i + 1 < ell then i + 1 else 0))) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  let v : Fin ell := ⟨i, List.mem_range.mp hi⟩
  obtain ⟨j, hj⟩ := hcyc v
  have h0 : (erdos1011RelabelMask s π m).testBit (Fin.castLE hle v).val =
      m.testBit (π.symm (Fin.castLE hle v)).val := by
    simpa only [Equiv.apply_symm_apply] using
      erdos1011_relabel_testBit (m := m) π (π.symm (Fin.castLE hle v))
  have h1 : (erdos1011RelabelMask s π m).testBit (Fin.castLE hle (erdos1011CycleNextFin v)).val =
      m.testBit (π.symm (Fin.castLE hle (erdos1011CycleNextFin v))).val := by
    simpa only [Equiv.apply_symm_apply] using
      erdos1011_relabel_testBit (m := m) π (π.symm (Fin.castLE hle (erdos1011CycleNextFin v)))
  have hj0 := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  change !((erdos1011RelabelMask s π m).testBit (Fin.castLE hle v).val &&
    (erdos1011RelabelMask s π m).testBit (Fin.castLE hle (erdos1011CycleNextFin v)).val) = true
  rw [h0,h1]
  rcases hj with ⟨hjL,hjR⟩ | ⟨hjL,hjR⟩
  · rw [hjL,hjR]
    exact hj0
  · rw [hjL,hjR, Bool.and_comm]
    exact hj0

theorem erdos1011_capUniverse_relabel_closed {s ell alpha m : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s)
    (hcyc : Erdos1011CyclePullback π hle)
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (hm : m ∈ erdos1011CapUniverse s ell alpha) :
    erdos1011RelabelMask s π m ∈ erdos1011CapUniverse s ell alpha := by
  have hmlt := (erdos1011_mem_capUniverse hm).1
  unfold erdos1011CapUniverse at hm ⊢
  obtain ⟨_,hcond⟩ := List.mem_filter.mp hm
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (erdos1011_relabel_lt π m),?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond ⊢
  refine ⟨⟨?_,?_⟩, erdos1011_cycle_independent_relabel π hle hcyc hcond.2⟩
  · intro hzero
    apply hcond.1.1
    apply erdos1011_relabel_inj π hmlt (Nat.two_pow_pos s)
    rwa [erdos1011_relabel_zero]
  · rw [erdos1011_relabel_weight π hmlt hw]
    exact hcond.1.2

theorem erdos1011_capUniverse_relabel_perm {s ell alpha : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s)
    (hcyc : Erdos1011CyclePullback π hle)
    (hcycInv : Erdos1011CyclePullback π.symm hle)
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card) :
    ((erdos1011CapUniverse s ell alpha).map (erdos1011RelabelMask s π)).Perm
      (erdos1011CapUniverse s ell alpha) := by
  apply erdos1011_relabel_universe_perm π
  · unfold erdos1011CapUniverse
    exact List.nodup_range.filter _
  · intro i hi
    exact (erdos1011_mem_capUniverse hi).1
  · intro i hi
    exact erdos1011_capUniverse_relabel_closed π hle hcyc hw hi
  · intro i hi
    exact erdos1011_capUniverse_relabel_closed π.symm hle hcycInv hw hi

#print axioms erdos1011_cycle_independent_relabel
#print axioms erdos1011_capUniverse_relabel_closed
#print axioms erdos1011_capUniverse_relabel_perm
