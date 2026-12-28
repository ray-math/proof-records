import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range661Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range661Table : List Erdos1011PriceWitness := [
  ⟨661, 1, 8, 6, 48⟩,
  ⟨661, 4, 8, 6, 46⟩,
  ⟨661, 5, 8, 6, 72⟩,
  ⟨661, 16, 8, 6, 48⟩,
  ⟨661, 17, 8, 6, 72⟩,
  ⟨661, 20, 8, 6, 72⟩,
  ⟨661, 21, 8, 8, 80⟩,
  ⟨661, 128, 8, 10, 46⟩,
  ⟨661, 129, 8, 10, 72⟩,
  ⟨661, 132, 8, 8, 72⟩,
  ⟨661, 133, 8, 10, 82⟩,
  ⟨661, 144, 8, 10, 72⟩,
  ⟨661, 145, 8, 10, 82⟩,
  ⟨661, 148, 8, 10, 82⟩,
  ⟨661, 149, 8, 10, 76⟩,
  ⟨661, 512, 8, 10, 46⟩,
  ⟨661, 513, 8, 10, 72⟩,
  ⟨661, 516, 8, 8, 72⟩,
  ⟨661, 517, 8, 10, 82⟩,
  ⟨661, 528, 8, 10, 72⟩,
  ⟨661, 529, 8, 10, 82⟩,
  ⟨661, 532, 8, 10, 82⟩,
  ⟨661, 533, 8, 10, 76⟩,
  ⟨661, 640, 6, 10, 60⟩,
  ⟨661, 641, 4, 10, 68⟩,
  ⟨661, 644, 6, 10, 70⟩,
  ⟨661, 645, 4, 10, 66⟩,
  ⟨661, 656, 4, 10, 68⟩,
  ⟨661, 657, 4, 10, 60⟩,
  ⟨661, 660, 4, 10, 66⟩,
  ⟨661, 661, 0, 10, 50⟩,
  ⟨662, 2, 8, 8, 44⟩,
  ⟨662, 4, 8, 6, 44⟩,
  ⟨662, 16, 8, 6, 42⟩,
  ⟨662, 18, 8, 8, 68⟩,
  ⟨662, 20, 8, 8, 68⟩,
  ⟨662, 128, 8, 8, 44⟩,
  ⟨662, 130, 8, 10, 70⟩,
  ⟨662, 132, 8, 8, 70⟩,
  ⟨662, 144, 8, 8, 68⟩,
  ⟨662, 146, 8, 10, 80⟩,
  ⟨662, 148, 8, 10, 80⟩,
  ⟨662, 512, 8, 8, 44⟩,
  ⟨662, 514, 8, 10, 70⟩,
  ⟨662, 516, 8, 8, 70⟩,
  ⟨662, 528, 8, 8, 68⟩,
  ⟨662, 530, 8, 10, 80⟩,
  ⟨662, 532, 8, 10, 80⟩,
  ⟨662, 640, 6, 10, 62⟩,
  ⟨662, 642, 6, 10, 68⟩,
  ⟨662, 644, 6, 10, 70⟩,
  ⟨662, 656, 6, 10, 72⟩,
  ⟨662, 658, 6, 10, 66⟩,
  ⟨662, 660, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L7Range661Keys : erdos1011PriceS10A5L7Range661Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range661Domain 661 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range661Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range661Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range661 {R J : Nat}
    (hR : 661 ≤ R ∧ R < 663) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range661Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range661Keys erdos1011PriceS10A5L7Range661Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range661
