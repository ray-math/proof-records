import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range905Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range905Table : List Erdos1011PriceWitness := [
  ⟨905, 1, 10, 6, 48⟩,
  ⟨905, 8, 10, 6, 48⟩,
  ⟨905, 9, 8, 8, 76⟩,
  ⟨905, 128, 8, 10, 50⟩,
  ⟨905, 129, 8, 10, 76⟩,
  ⟨905, 136, 8, 10, 76⟩,
  ⟨905, 137, 8, 10, 86⟩,
  ⟨905, 256, 8, 10, 50⟩,
  ⟨905, 257, 8, 10, 76⟩,
  ⟨905, 264, 8, 10, 76⟩,
  ⟨905, 265, 8, 10, 86⟩,
  ⟨905, 384, 8, 10, 72⟩,
  ⟨905, 385, 8, 10, 82⟩,
  ⟨905, 392, 8, 10, 82⟩,
  ⟨905, 393, 8, 10, 76⟩,
  ⟨905, 512, 8, 10, 50⟩,
  ⟨905, 513, 8, 10, 76⟩,
  ⟨905, 520, 8, 10, 76⟩,
  ⟨905, 521, 8, 10, 86⟩,
  ⟨905, 640, 8, 10, 72⟩,
  ⟨905, 641, 8, 10, 82⟩,
  ⟨905, 648, 8, 10, 82⟩,
  ⟨905, 649, 8, 10, 76⟩,
  ⟨905, 768, 8, 10, 72⟩,
  ⟨905, 769, 8, 10, 82⟩,
  ⟨905, 776, 8, 10, 82⟩,
  ⟨905, 777, 8, 10, 76⟩,
  ⟨905, 896, 6, 10, 70⟩,
  ⟨905, 897, 4, 10, 66⟩,
  ⟨905, 904, 4, 10, 66⟩,
  ⟨905, 905, 0, 10, 50⟩,
  ⟨906, 2, 10, 6, 48⟩,
  ⟨906, 8, 10, 6, 48⟩,
  ⟨906, 10, 8, 8, 76⟩,
  ⟨906, 128, 8, 10, 50⟩,
  ⟨906, 130, 8, 10, 76⟩,
  ⟨906, 136, 8, 10, 76⟩,
  ⟨906, 138, 8, 10, 86⟩,
  ⟨906, 256, 8, 10, 50⟩,
  ⟨906, 258, 8, 10, 76⟩,
  ⟨906, 264, 8, 10, 76⟩,
  ⟨906, 266, 8, 10, 86⟩,
  ⟨906, 384, 8, 10, 72⟩,
  ⟨906, 386, 8, 10, 82⟩,
  ⟨906, 392, 8, 10, 82⟩,
  ⟨906, 394, 8, 10, 76⟩,
  ⟨906, 512, 8, 10, 50⟩,
  ⟨906, 514, 8, 10, 76⟩,
  ⟨906, 520, 8, 10, 76⟩,
  ⟨906, 522, 8, 10, 86⟩,
  ⟨906, 640, 8, 10, 72⟩,
  ⟨906, 642, 8, 10, 82⟩,
  ⟨906, 648, 8, 10, 82⟩,
  ⟨906, 650, 8, 10, 76⟩,
  ⟨906, 768, 8, 10, 72⟩,
  ⟨906, 770, 8, 10, 82⟩,
  ⟨906, 776, 8, 10, 82⟩,
  ⟨906, 778, 8, 10, 76⟩,
  ⟨906, 896, 6, 10, 70⟩,
  ⟨906, 898, 4, 10, 66⟩,
  ⟨906, 904, 4, 10, 66⟩,
  ⟨906, 906, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range905Keys : erdos1011PriceS10A5L5Range905Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range905Domain 905 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range905Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range905Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range905 {R J : Nat}
    (hR : 905 ≤ R ∧ R < 907) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range905Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range905Keys erdos1011PriceS10A5L5Range905Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range905
