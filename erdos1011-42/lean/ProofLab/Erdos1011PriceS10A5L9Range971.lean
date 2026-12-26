import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range971Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range971Table : List Erdos1011PriceWitness := [
  ⟨971, 1, 6, 6, 42⟩,
  ⟨971, 2, 6, 4, 40⟩,
  ⟨971, 8, 6, 2, 40⟩,
  ⟨971, 9, 4, 6, 66⟩,
  ⟨971, 10, 4, 4, 68⟩,
  ⟨971, 64, 6, 4, 42⟩,
  ⟨971, 65, 4, 6, 66⟩,
  ⟨971, 66, 4, 4, 68⟩,
  ⟨971, 72, 4, 4, 66⟩,
  ⟨971, 73, 4, 6, 80⟩,
  ⟨971, 74, 4, 6, 82⟩,
  ⟨971, 128, 6, 6, 42⟩,
  ⟨971, 129, 4, 6, 66⟩,
  ⟨971, 130, 4, 6, 66⟩,
  ⟨971, 136, 4, 6, 66⟩,
  ⟨971, 137, 4, 6, 82⟩,
  ⟨971, 138, 4, 6, 82⟩,
  ⟨971, 256, 6, 6, 42⟩,
  ⟨971, 258, 4, 6, 66⟩,
  ⟨971, 264, 4, 6, 66⟩,
  ⟨971, 266, 4, 6, 82⟩,
  ⟨971, 320, 4, 6, 66⟩,
  ⟨971, 322, 4, 6, 82⟩,
  ⟨971, 328, 4, 6, 80⟩,
  ⟨971, 330, 4, 6, 92⟩,
  ⟨971, 512, 6, 6, 42⟩,
  ⟨971, 513, 4, 6, 66⟩,
  ⟨971, 514, 4, 6, 66⟩,
  ⟨971, 520, 4, 6, 66⟩,
  ⟨971, 521, 4, 6, 82⟩,
  ⟨971, 522, 4, 6, 82⟩,
  ⟨971, 576, 4, 6, 66⟩,
  ⟨971, 577, 4, 8, 82⟩,
  ⟨971, 578, 4, 6, 82⟩,
  ⟨971, 584, 4, 6, 80⟩,
  ⟨971, 585, 3, 8, 90⟩,
  ⟨971, 586, 4, 6, 92⟩,
  ⟨971, 640, 4, 6, 66⟩,
  ⟨971, 641, 4, 8, 82⟩,
  ⟨971, 642, 4, 8, 82⟩,
  ⟨971, 648, 4, 6, 82⟩,
  ⟨971, 649, 3, 8, 92⟩,
  ⟨971, 650, 4, 8, 92⟩,
  ⟨971, 768, 4, 6, 66⟩,
  ⟨971, 770, 4, 8, 82⟩,
  ⟨971, 776, 4, 6, 82⟩,
  ⟨971, 778, 4, 8, 92⟩,
  ⟨971, 832, 4, 8, 82⟩,
  ⟨971, 834, 4, 8, 92⟩,
  ⟨971, 840, 4, 8, 90⟩,
  ⟨971, 842, 4, 8, 96⟩,
  ⟨972, 4, 6, 6, 36⟩,
  ⟨972, 8, 6, 6, 36⟩,
  ⟨972, 64, 6, 6, 36⟩,
  ⟨972, 68, 6, 6, 62⟩,
  ⟨972, 72, 6, 6, 60⟩,
  ⟨972, 128, 6, 6, 36⟩,
  ⟨972, 132, 6, 6, 64⟩,
  ⟨972, 136, 6, 6, 64⟩,
  ⟨972, 256, 6, 6, 36⟩,
  ⟨972, 260, 6, 6, 60⟩,
  ⟨972, 264, 6, 6, 62⟩,
  ⟨972, 320, 6, 6, 62⟩,
  ⟨972, 324, 6, 6, 78⟩,
  ⟨972, 328, 6, 6, 78⟩,
  ⟨972, 512, 6, 6, 36⟩,
  ⟨972, 516, 6, 6, 64⟩,
  ⟨972, 520, 6, 6, 64⟩,
  ⟨972, 576, 6, 6, 64⟩,
  ⟨972, 580, 4, 8, 78⟩,
  ⟨972, 584, 4, 8, 76⟩,
  ⟨972, 640, 4, 8, 64⟩,
  ⟨972, 644, 4, 8, 76⟩,
  ⟨972, 648, 4, 8, 76⟩,
  ⟨972, 768, 6, 6, 64⟩,
  ⟨972, 772, 4, 8, 76⟩,
  ⟨972, 776, 4, 8, 78⟩,
  ⟨972, 832, 4, 8, 78⟩,
  ⟨972, 836, 4, 8, 82⟩,
  ⟨972, 840, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range971Keys : erdos1011PriceS10A5L9Range971Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range971Domain 971 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range971Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range971Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range971 {R J : Nat}
    (hR : 971 ≤ R ∧ R < 973) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range971Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range971Keys erdos1011PriceS10A5L9Range971Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range971
