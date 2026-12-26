import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range922Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range922Table : List Erdos1011PriceWitness := [
  ⟨922, 2, 8, 4, 52⟩,
  ⟨922, 8, 8, 6, 54⟩,
  ⟨922, 10, 8, 6, 86⟩,
  ⟨922, 16, 8, 6, 54⟩,
  ⟨922, 18, 8, 6, 86⟩,
  ⟨922, 128, 8, 8, 54⟩,
  ⟨922, 130, 8, 8, 86⟩,
  ⟨922, 136, 8, 8, 88⟩,
  ⟨922, 138, 8, 8, 106⟩,
  ⟨922, 144, 8, 8, 88⟩,
  ⟨922, 146, 8, 8, 106⟩,
  ⟨922, 256, 8, 8, 54⟩,
  ⟨922, 258, 8, 8, 86⟩,
  ⟨922, 264, 8, 8, 88⟩,
  ⟨922, 266, 8, 8, 106⟩,
  ⟨922, 272, 8, 8, 88⟩,
  ⟨922, 274, 8, 8, 106⟩,
  ⟨922, 384, 6, 10, 84⟩,
  ⟨922, 386, 6, 10, 100⟩,
  ⟨922, 392, 6, 10, 98⟩,
  ⟨922, 394, 6, 10, 102⟩,
  ⟨922, 400, 6, 10, 98⟩,
  ⟨922, 402, 6, 10, 102⟩,
  ⟨922, 512, 8, 8, 54⟩,
  ⟨922, 514, 8, 8, 86⟩,
  ⟨922, 520, 8, 8, 88⟩,
  ⟨922, 522, 8, 8, 106⟩,
  ⟨922, 528, 8, 8, 88⟩,
  ⟨922, 530, 8, 8, 106⟩,
  ⟨922, 640, 6, 10, 84⟩,
  ⟨922, 642, 6, 10, 100⟩,
  ⟨922, 648, 6, 10, 98⟩,
  ⟨922, 650, 6, 10, 102⟩,
  ⟨922, 656, 6, 10, 98⟩,
  ⟨922, 658, 6, 10, 102⟩,
  ⟨922, 768, 6, 10, 84⟩,
  ⟨922, 770, 6, 10, 100⟩,
  ⟨922, 776, 6, 10, 98⟩,
  ⟨922, 778, 6, 10, 102⟩,
  ⟨922, 784, 6, 10, 98⟩,
  ⟨922, 786, 6, 10, 102⟩,
  ⟨922, 896, 4, 10, 88⟩,
  ⟨922, 898, 4, 10, 92⟩,
  ⟨922, 904, 4, 10, 84⟩,
  ⟨922, 906, 4, 10, 80⟩,
  ⟨922, 912, 4, 10, 84⟩,
  ⟨922, 914, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range922Keys : erdos1011PriceS10A5L5Range922Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range922Domain 922 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range922Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range922Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range922 {R J : Nat}
    (hR : 922 ≤ R ∧ R < 923) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range922Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range922Keys erdos1011PriceS10A5L5Range922Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range922
