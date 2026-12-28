import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range853Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range853Table : List Erdos1011PriceWitness := [
  ⟨853, 1, 8, 6, 50⟩,
  ⟨853, 4, 8, 4, 48⟩,
  ⟨853, 5, 6, 6, 78⟩,
  ⟨853, 16, 8, 4, 48⟩,
  ⟨853, 17, 6, 6, 76⟩,
  ⟨853, 20, 6, 6, 76⟩,
  ⟨853, 21, 6, 6, 92⟩,
  ⟨853, 64, 8, 4, 48⟩,
  ⟨853, 65, 6, 6, 76⟩,
  ⟨853, 68, 6, 4, 76⟩,
  ⟨853, 69, 6, 6, 90⟩,
  ⟨853, 80, 6, 6, 76⟩,
  ⟨853, 81, 6, 6, 88⟩,
  ⟨853, 84, 6, 6, 88⟩,
  ⟨853, 85, 6, 6, 94⟩,
  ⟨853, 256, 8, 6, 50⟩,
  ⟨853, 260, 6, 6, 76⟩,
  ⟨853, 272, 6, 6, 76⟩,
  ⟨853, 276, 6, 6, 88⟩,
  ⟨853, 320, 6, 6, 78⟩,
  ⟨853, 324, 6, 6, 90⟩,
  ⟨853, 336, 6, 6, 92⟩,
  ⟨853, 340, 6, 6, 94⟩,
  ⟨853, 512, 6, 8, 44⟩,
  ⟨853, 513, 4, 8, 68⟩,
  ⟨853, 516, 6, 8, 70⟩,
  ⟨853, 517, 4, 8, 80⟩,
  ⟨853, 528, 6, 8, 70⟩,
  ⟨853, 529, 4, 8, 78⟩,
  ⟨853, 532, 4, 8, 84⟩,
  ⟨853, 533, 4, 8, 84⟩,
  ⟨853, 576, 6, 8, 70⟩,
  ⟨853, 577, 4, 8, 78⟩,
  ⟨853, 580, 4, 8, 84⟩,
  ⟨853, 581, 4, 8, 82⟩,
  ⟨853, 592, 4, 8, 84⟩,
  ⟨853, 593, 4, 8, 80⟩,
  ⟨853, 596, 4, 8, 86⟩,
  ⟨853, 597, 4, 8, 80⟩,
  ⟨853, 768, 4, 8, 68⟩,
  ⟨853, 772, 4, 8, 78⟩,
  ⟨853, 784, 4, 8, 78⟩,
  ⟨853, 788, 4, 8, 80⟩,
  ⟨853, 832, 4, 8, 80⟩,
  ⟨853, 836, 4, 8, 82⟩,
  ⟨853, 848, 4, 8, 84⟩,
  ⟨853, 852, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range853Keys : erdos1011PriceS10A5L9Range853Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range853Domain 853 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range853Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range853Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range853 {R J : Nat}
    (hR : 853 ≤ R ∧ R < 854) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range853Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range853Keys erdos1011PriceS10A5L9Range853Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range853
