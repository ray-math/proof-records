import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange561Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange561Table : List Erdos1011PriceWitness := [
  ⟨561, 1, 10, 8, 40⟩,
  ⟨561, 16, 10, 10, 42⟩,
  ⟨561, 17, 10, 10, 62⟩,
  ⟨561, 32, 10, 8, 42⟩,
  ⟨561, 33, 10, 10, 62⟩,
  ⟨561, 512, 8, 10, 42⟩,
  ⟨561, 513, 8, 10, 60⟩,
  ⟨561, 528, 8, 12, 58⟩,
  ⟨561, 529, 8, 12, 62⟩,
  ⟨561, 544, 8, 10, 60⟩,
  ⟨561, 545, 8, 12, 64⟩,
  ⟨562, 2, 10, 8, 40⟩,
  ⟨562, 16, 10, 10, 40⟩,
  ⟨562, 18, 10, 10, 60⟩,
  ⟨562, 32, 10, 10, 40⟩,
  ⟨562, 34, 10, 10, 60⟩,
  ⟨562, 512, 10, 10, 40⟩,
  ⟨562, 514, 8, 10, 62⟩,
  ⟨562, 528, 8, 10, 62⟩,
  ⟨562, 530, 8, 12, 64⟩,
  ⟨562, 544, 8, 10, 62⟩,
  ⟨562, 546, 8, 12, 64⟩,
  ⟨563, 1, 8, 8, 48⟩,
  ⟨563, 2, 8, 8, 48⟩,
  ⟨563, 16, 8, 8, 48⟩,
  ⟨563, 17, 8, 8, 74⟩,
  ⟨563, 18, 8, 10, 72⟩,
  ⟨563, 32, 8, 8, 48⟩,
  ⟨563, 33, 8, 8, 76⟩,
  ⟨563, 34, 8, 8, 74⟩,
  ⟨563, 512, 8, 10, 46⟩,
  ⟨563, 513, 8, 10, 72⟩,
  ⟨563, 514, 8, 10, 72⟩,
  ⟨563, 528, 8, 10, 72⟩,
  ⟨563, 529, 8, 10, 84⟩,
  ⟨563, 530, 6, 10, 80⟩,
  ⟨563, 544, 8, 10, 72⟩,
  ⟨563, 545, 8, 10, 86⟩,
  ⟨563, 546, 8, 10, 84⟩,
  ⟨564, 4, 10, 8, 40⟩,
  ⟨564, 16, 10, 8, 42⟩,
  ⟨564, 20, 10, 10, 62⟩,
  ⟨564, 32, 10, 10, 42⟩,
  ⟨564, 36, 10, 10, 62⟩,
  ⟨564, 512, 8, 10, 42⟩,
  ⟨564, 516, 8, 10, 60⟩,
  ⟨564, 528, 8, 10, 60⟩,
  ⟨564, 532, 8, 12, 64⟩,
  ⟨564, 544, 8, 12, 58⟩,
  ⟨564, 548, 8, 12, 62⟩,
  ⟨565, 1, 10, 6, 50⟩,
  ⟨565, 4, 10, 6, 50⟩,
  ⟨565, 5, 10, 8, 78⟩,
  ⟨565, 16, 10, 8, 52⟩,
  ⟨565, 17, 10, 8, 80⟩,
  ⟨565, 20, 10, 8, 82⟩,
  ⟨565, 21, 10, 8, 92⟩,
  ⟨565, 32, 10, 8, 52⟩,
  ⟨565, 33, 10, 8, 82⟩,
  ⟨565, 36, 10, 8, 80⟩,
  ⟨565, 37, 10, 8, 92⟩,
  ⟨565, 512, 8, 10, 48⟩,
  ⟨565, 513, 8, 10, 74⟩,
  ⟨565, 516, 8, 10, 74⟩,
  ⟨565, 517, 8, 10, 84⟩,
  ⟨565, 528, 8, 10, 74⟩,
  ⟨565, 529, 6, 10, 84⟩,
  ⟨565, 532, 6, 10, 86⟩,
  ⟨565, 533, 8, 10, 82⟩,
  ⟨565, 544, 8, 10, 74⟩,
  ⟨565, 545, 6, 10, 86⟩,
  ⟨565, 548, 6, 10, 84⟩,
  ⟨565, 549, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange561Keys : erdos1011PriceS10A6L7EdgeRange561Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange561Domain 561 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange561Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange561Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange561 {R J : Nat}
    (hR : 561 ≤ R ∧ R < 566) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange561Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange561Keys erdos1011PriceS10A6L7EdgeRange561Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange561
