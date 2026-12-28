import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range758Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range758Table : List Erdos1011PriceWitness := [
  ⟨758, 2, 6, 4, 42⟩,
  ⟨758, 4, 6, 4, 40⟩,
  ⟨758, 16, 6, 4, 40⟩,
  ⟨758, 18, 4, 4, 66⟩,
  ⟨758, 20, 4, 4, 68⟩,
  ⟨758, 32, 4, 6, 42⟩,
  ⟨758, 34, 4, 6, 64⟩,
  ⟨758, 36, 4, 6, 64⟩,
  ⟨758, 64, 4, 6, 42⟩,
  ⟨758, 66, 4, 6, 64⟩,
  ⟨758, 68, 4, 6, 64⟩,
  ⟨758, 80, 4, 6, 64⟩,
  ⟨758, 82, 4, 6, 80⟩,
  ⟨758, 84, 4, 6, 82⟩,
  ⟨758, 128, 6, 4, 42⟩,
  ⟨758, 130, 4, 6, 64⟩,
  ⟨758, 132, 4, 4, 66⟩,
  ⟨758, 144, 4, 4, 66⟩,
  ⟨758, 146, 4, 6, 78⟩,
  ⟨758, 148, 4, 6, 82⟩,
  ⟨758, 160, 4, 6, 64⟩,
  ⟨758, 162, 4, 6, 80⟩,
  ⟨758, 164, 4, 6, 80⟩,
  ⟨758, 512, 4, 6, 42⟩,
  ⟨758, 514, 4, 6, 64⟩,
  ⟨758, 516, 4, 6, 64⟩,
  ⟨758, 528, 4, 6, 64⟩,
  ⟨758, 530, 4, 6, 80⟩,
  ⟨758, 532, 4, 6, 82⟩,
  ⟨758, 544, 4, 6, 64⟩,
  ⟨758, 546, 3, 8, 80⟩,
  ⟨758, 548, 4, 8, 80⟩,
  ⟨758, 576, 4, 6, 64⟩,
  ⟨758, 578, 4, 8, 80⟩,
  ⟨758, 580, 4, 8, 80⟩,
  ⟨758, 592, 4, 8, 80⟩,
  ⟨758, 594, 3, 8, 90⟩,
  ⟨758, 596, 4, 8, 92⟩,
  ⟨758, 640, 4, 6, 64⟩,
  ⟨758, 642, 4, 6, 80⟩,
  ⟨758, 644, 4, 6, 80⟩,
  ⟨758, 656, 4, 6, 80⟩,
  ⟨758, 658, 3, 8, 88⟩,
  ⟨758, 660, 4, 8, 92⟩,
  ⟨758, 672, 4, 8, 80⟩,
  ⟨758, 674, 3, 8, 87⟩,
  ⟨758, 676, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range758Keys : erdos1011PriceS10A5L9Range758Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range758Domain 758 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range758Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range758Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range758 {R J : Nat}
    (hR : 758 ≤ R ∧ R < 759) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range758Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range758Keys erdos1011PriceS10A5L9Range758Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range758
