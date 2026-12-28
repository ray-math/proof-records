import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range791Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range791Table : List Erdos1011PriceWitness := [
  ⟨791, 1, 6, 6, 42⟩,
  ⟨791, 2, 6, 6, 42⟩,
  ⟨791, 4, 6, 4, 42⟩,
  ⟨791, 5, 6, 6, 68⟩,
  ⟨791, 16, 6, 4, 40⟩,
  ⟨791, 17, 6, 6, 66⟩,
  ⟨791, 18, 6, 6, 66⟩,
  ⟨791, 20, 6, 6, 66⟩,
  ⟨791, 21, 6, 8, 82⟩,
  ⟨791, 256, 6, 6, 42⟩,
  ⟨791, 258, 6, 8, 68⟩,
  ⟨791, 260, 6, 6, 66⟩,
  ⟨791, 272, 6, 6, 66⟩,
  ⟨791, 274, 6, 8, 82⟩,
  ⟨791, 276, 6, 6, 80⟩,
  ⟨791, 512, 6, 6, 42⟩,
  ⟨791, 513, 4, 8, 68⟩,
  ⟨791, 514, 4, 8, 68⟩,
  ⟨791, 516, 6, 6, 68⟩,
  ⟨791, 517, 4, 8, 80⟩,
  ⟨791, 528, 6, 6, 66⟩,
  ⟨791, 529, 4, 8, 80⟩,
  ⟨791, 530, 4, 8, 80⟩,
  ⟨791, 532, 6, 8, 82⟩,
  ⟨791, 533, 4, 8, 88⟩,
  ⟨791, 768, 6, 8, 68⟩,
  ⟨791, 770, 4, 8, 80⟩,
  ⟨791, 772, 6, 8, 82⟩,
  ⟨791, 784, 6, 8, 82⟩,
  ⟨791, 786, 4, 8, 86⟩,
  ⟨791, 788, 6, 8, 86⟩,
  ⟨792, 8, 8, 8, 34⟩,
  ⟨792, 16, 8, 8, 34⟩,
  ⟨792, 256, 8, 6, 32⟩,
  ⟨792, 264, 8, 8, 50⟩,
  ⟨792, 272, 8, 8, 50⟩,
  ⟨792, 512, 8, 8, 34⟩,
  ⟨792, 520, 6, 10, 48⟩,
  ⟨792, 528, 6, 10, 48⟩,
  ⟨792, 768, 6, 8, 50⟩,
  ⟨792, 776, 6, 10, 52⟩,
  ⟨792, 784, 6, 10, 52⟩,
  ⟨793, 1, 6, 6, 38⟩,
  ⟨793, 8, 6, 6, 38⟩,
  ⟨793, 9, 6, 8, 56⟩,
  ⟨793, 16, 6, 6, 38⟩,
  ⟨793, 17, 6, 8, 58⟩,
  ⟨793, 256, 6, 6, 38⟩,
  ⟨793, 264, 6, 8, 58⟩,
  ⟨793, 272, 6, 6, 60⟩,
  ⟨793, 512, 6, 8, 36⟩,
  ⟨793, 513, 6, 8, 56⟩,
  ⟨793, 520, 6, 8, 56⟩,
  ⟨793, 521, 6, 8, 66⟩,
  ⟨793, 528, 6, 8, 56⟩,
  ⟨793, 529, 6, 8, 68⟩,
  ⟨793, 768, 6, 8, 56⟩,
  ⟨793, 776, 6, 8, 68⟩,
  ⟨793, 784, 6, 8, 68⟩]

theorem erdos1011PriceS10A5L9Range791Keys : erdos1011PriceS10A5L9Range791Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range791Domain 791 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range791Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range791Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range791 {R J : Nat}
    (hR : 791 ≤ R ∧ R < 794) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range791Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range791Keys erdos1011PriceS10A5L9Range791Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range791
