import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range871Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range871Table : List Erdos1011PriceWitness := [
  ⟨871, 1, 4, 6, 42⟩,
  ⟨871, 2, 4, 6, 42⟩,
  ⟨871, 4, 6, 4, 42⟩,
  ⟨871, 5, 4, 6, 64⟩,
  ⟨871, 32, 6, 4, 42⟩,
  ⟨871, 33, 4, 6, 64⟩,
  ⟨871, 34, 4, 6, 64⟩,
  ⟨871, 36, 4, 6, 64⟩,
  ⟨871, 37, 4, 6, 80⟩,
  ⟨871, 64, 6, 4, 40⟩,
  ⟨871, 65, 4, 6, 64⟩,
  ⟨871, 66, 4, 6, 64⟩,
  ⟨871, 68, 4, 4, 66⟩,
  ⟨871, 69, 4, 6, 80⟩,
  ⟨871, 256, 6, 4, 40⟩,
  ⟨871, 258, 4, 6, 64⟩,
  ⟨871, 260, 4, 4, 66⟩,
  ⟨871, 288, 4, 4, 66⟩,
  ⟨871, 290, 4, 6, 80⟩,
  ⟨871, 292, 4, 6, 78⟩,
  ⟨871, 320, 4, 4, 68⟩,
  ⟨871, 322, 4, 6, 82⟩,
  ⟨871, 324, 4, 6, 82⟩,
  ⟨871, 512, 4, 6, 42⟩,
  ⟨871, 513, 4, 6, 64⟩,
  ⟨871, 514, 4, 6, 64⟩,
  ⟨871, 516, 4, 6, 64⟩,
  ⟨871, 517, 4, 8, 80⟩,
  ⟨871, 544, 4, 6, 64⟩,
  ⟨871, 545, 3, 8, 80⟩,
  ⟨871, 546, 4, 8, 80⟩,
  ⟨871, 548, 4, 6, 80⟩,
  ⟨871, 549, 3, 8, 87⟩,
  ⟨871, 576, 4, 6, 64⟩,
  ⟨871, 577, 4, 8, 80⟩,
  ⟨871, 578, 4, 8, 80⟩,
  ⟨871, 580, 4, 6, 80⟩,
  ⟨871, 581, 3, 8, 90⟩,
  ⟨871, 768, 4, 6, 64⟩,
  ⟨871, 770, 4, 8, 80⟩,
  ⟨871, 772, 4, 6, 80⟩,
  ⟨871, 800, 4, 6, 80⟩,
  ⟨871, 802, 3, 8, 90⟩,
  ⟨871, 804, 3, 8, 88⟩,
  ⟨871, 832, 4, 6, 82⟩,
  ⟨871, 834, 4, 8, 92⟩,
  ⟨871, 836, 4, 8, 92⟩,
  ⟨872, 8, 8, 6, 40⟩,
  ⟨872, 32, 8, 6, 42⟩,
  ⟨872, 40, 8, 8, 66⟩,
  ⟨872, 64, 8, 6, 42⟩,
  ⟨872, 72, 8, 6, 64⟩,
  ⟨872, 256, 8, 6, 40⟩,
  ⟨872, 264, 8, 6, 62⟩,
  ⟨872, 288, 8, 6, 64⟩,
  ⟨872, 296, 8, 8, 74⟩,
  ⟨872, 320, 8, 8, 66⟩,
  ⟨872, 328, 8, 8, 74⟩,
  ⟨872, 512, 6, 8, 38⟩,
  ⟨872, 520, 6, 8, 58⟩,
  ⟨872, 544, 6, 8, 58⟩,
  ⟨872, 552, 6, 10, 68⟩,
  ⟨872, 576, 6, 8, 58⟩,
  ⟨872, 584, 6, 8, 66⟩,
  ⟨872, 768, 6, 8, 58⟩,
  ⟨872, 776, 6, 8, 66⟩,
  ⟨872, 800, 6, 8, 66⟩,
  ⟨872, 808, 6, 10, 66⟩,
  ⟨872, 832, 6, 10, 68⟩,
  ⟨872, 840, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L9Range871Keys : erdos1011PriceS10A5L9Range871Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range871Domain 871 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range871Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range871Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range871 {R J : Nat}
    (hR : 871 ≤ R ∧ R < 873) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range871Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range871Keys erdos1011PriceS10A5L9Range871Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range871
