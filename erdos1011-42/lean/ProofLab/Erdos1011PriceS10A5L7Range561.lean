import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range561Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range561Table : List Erdos1011PriceWitness := [
  ⟨561, 1, 10, 8, 38⟩,
  ⟨561, 16, 10, 10, 40⟩,
  ⟨561, 17, 10, 10, 60⟩,
  ⟨561, 32, 10, 8, 40⟩,
  ⟨561, 33, 10, 10, 60⟩,
  ⟨561, 512, 8, 10, 40⟩,
  ⟨561, 513, 8, 10, 58⟩,
  ⟨561, 528, 8, 10, 54⟩,
  ⟨561, 529, 8, 10, 56⟩,
  ⟨561, 544, 8, 10, 56⟩,
  ⟨561, 545, 8, 10, 58⟩,
  ⟨562, 2, 10, 8, 40⟩,
  ⟨562, 16, 10, 10, 40⟩,
  ⟨562, 18, 10, 10, 60⟩,
  ⟨562, 32, 10, 10, 40⟩,
  ⟨562, 34, 10, 10, 60⟩,
  ⟨562, 512, 10, 10, 40⟩,
  ⟨562, 514, 8, 10, 60⟩,
  ⟨562, 528, 8, 10, 58⟩,
  ⟨562, 530, 8, 10, 58⟩,
  ⟨562, 544, 8, 10, 58⟩,
  ⟨562, 546, 8, 10, 58⟩,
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
  ⟨563, 514, 8, 10, 70⟩,
  ⟨563, 528, 8, 10, 70⟩,
  ⟨563, 529, 8, 10, 80⟩,
  ⟨563, 530, 6, 10, 74⟩,
  ⟨563, 544, 8, 10, 72⟩,
  ⟨563, 545, 8, 10, 82⟩,
  ⟨563, 546, 8, 10, 80⟩,
  ⟨564, 4, 10, 8, 38⟩,
  ⟨564, 16, 10, 8, 40⟩,
  ⟨564, 20, 10, 10, 60⟩,
  ⟨564, 32, 10, 10, 40⟩,
  ⟨564, 36, 10, 10, 60⟩,
  ⟨564, 512, 8, 10, 40⟩,
  ⟨564, 516, 8, 10, 58⟩,
  ⟨564, 528, 8, 10, 56⟩,
  ⟨564, 532, 8, 10, 58⟩,
  ⟨564, 544, 8, 10, 54⟩,
  ⟨564, 548, 8, 10, 56⟩,
  ⟨565, 1, 10, 6, 48⟩,
  ⟨565, 4, 10, 6, 48⟩,
  ⟨565, 5, 10, 8, 76⟩,
  ⟨565, 16, 10, 8, 50⟩,
  ⟨565, 17, 8, 8, 78⟩,
  ⟨565, 20, 8, 8, 80⟩,
  ⟨565, 21, 8, 8, 90⟩,
  ⟨565, 32, 10, 8, 50⟩,
  ⟨565, 33, 8, 8, 80⟩,
  ⟨565, 36, 8, 8, 78⟩,
  ⟨565, 37, 8, 8, 90⟩,
  ⟨565, 512, 8, 10, 46⟩,
  ⟨565, 513, 8, 10, 72⟩,
  ⟨565, 516, 8, 10, 72⟩,
  ⟨565, 517, 8, 10, 82⟩,
  ⟨565, 528, 8, 10, 70⟩,
  ⟨565, 529, 6, 10, 80⟩,
  ⟨565, 532, 6, 10, 80⟩,
  ⟨565, 533, 8, 10, 74⟩,
  ⟨565, 544, 8, 10, 70⟩,
  ⟨565, 545, 6, 10, 80⟩,
  ⟨565, 548, 6, 10, 80⟩,
  ⟨565, 549, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range561Keys : erdos1011PriceS10A5L7Range561Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range561Domain 561 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range561Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range561Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range561 {R J : Nat}
    (hR : 561 ≤ R ∧ R < 566) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range561Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range561Keys erdos1011PriceS10A5L7Range561Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range561
